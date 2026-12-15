/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.MemBitKernelBase

/-!
# Per-Instruction Symbolic Execution Lemmas for `MemBitKernel`

Shard 2 of the `MemBitKernel` soundness proof: pointer/indexed-4 resolution, register/arithmetic/
bitwise/memory/scan single-instruction execution lemmas, and `stepBitSym_exec`, plus canonical
unfolding lemmas `runMemBitCore_eq_spec` and `execMemBitKernelHi_eq`.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

/-! ## 0. Tiny Pure Match-Elimination Helpers (Zero `unfold_op`, Zero `simp`) -/

private abbrev BitRegStepOut (P : Prog) (ns : Nat) (sIdx : Slot)
    (hi0 hi mem0 mem : ByteArray) (hmem0 : mem0.size < USize.size)
    (st' : BitSymState) (pc : USize) : Prop :=
  ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
    BitSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem'

private theorem invSlot_val {ns : Nat} {sIdx idx : Slot} {hi0 mem0 : ByteArray}
    {hmem0 : mem0.size < USize.size} {v : UInt64}
    (h : BitSymValSem ns sIdx hi0 mem0 hmem0 (.inv (.slot idx)) v) : v = getSlotD hi0 idx := by
  unfold BitSymValSem evalInvD evalInvExpr getSlotOptD at h; exact (Option.some.inj h.2).symm

private theorem bit_slot_lt {ns : Nat} {sIdx a : Slot} {hi0 hi mem0 mem : ByteArray}
    {hmem0 : mem0.size < USize.size} {st : BitSymState} {sv : BitSymVal}
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hv : st.slots.getD a.toNat .unk = sv) (hne : sv ≠ .unk) : a.toNat < ns :=
  hinv.slotsSz ▸ bitSymVal_lt_ns (hv.symm ▸ hne)

private theorem bit_ba2 {a b : Bool} {R : Prop} (h : (a && b) = true)
    (k : a = true → b = true → R) : R :=
  let ⟨ha, hb⟩ := (Bool.and_eq_true a b).mp h; k ha hb

private theorem bit_ba3 {a b c : Bool} {R : Prop} (h : (a && b && c) = true)
    (k : a = true → b = true → c = true → R) : R :=
  bit_ba2 h fun h1 hc => bit_ba2 h1 fun ha hb => k ha hb hc

private theorem bit_not_eq_false {b : Bool} (h : (!b) = true) : b = false := by
  cases b; rfl; cases h

private theorem bit_ite_opt {c : Bool} {α : Type} {t : Option α} {x : α}
    (h : (if c = true then t else none) = some x) : c = true ∧ t = some x := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩

private theorem bit_ite_opt_p {p : Prop} [Decidable p] {α : Type} {t : Option α} {x : α}
    (h : (if p then t else none) = some x) : p ∧ t = some x := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [ite_eq_right hp] at h; cases h

private theorem bit_or_false_elim {a b : Bool} (h : (a || b) = false) :
    a = false ∧ b = false := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

private theorem bit_or3_false_elim {a b c : Bool} (h : (a || b || c) = false) :
    a = false ∧ b = false ∧ c = false :=
  let ⟨h1, hc⟩ := bit_or_false_elim h
  let ⟨ha, hb⟩ := bit_or_false_elim h1
  ⟨ha, hb, hc⟩

private theorem bit_ite_false_opt {c : Bool} {α : Type} {e : Option α} {x : α}
    (h : (if c = true then none else e) = some x) : c = false ∧ e = some x := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩

private theorem bit_addM_elim {fe ss : Nat} {sIdx d a b : Slot} {mask : UInt64}
    {st st' : BitSymState} (h : stepBitSym fe ss sIdx st (.addM d a b mask) = some st') :
    (mask = 0xffffffffffffffff ∧
      ∃ s1 s2 eB w idx off? off32,
        (s1 = a ∧ s2 = b ∨ s1 = b ∧ s2 = a) ∧
        st.slots.getD s1.toNat .unk = .inv eB ∧
        st.slots.getD s2.toNat .unk = .byteOff w idx off? off32 ∧
        st.setSlot d (.ptrAddr w idx { base := eB, off? := off?, off32 := off32, disp := 0 }) =
          some st') ∨
    (∃ (off32 : Bool) (s1 s2 : Slot) (eO : InvExpr),
      mask = (if off32 then 0xffffffff else 0xffffffffffffffff) ∧
      (s1 = a ∧ s2 = b ∨ s1 = b ∧ s2 = a) ∧
      st.slots.getD s1.toNat .unk = .inv eO ∧
      st.slots.getD s2.toNat .unk = .inv (.slot sIdx) ∧
      st.setSlot d (.offIdx sIdx (some eO) off32) = some st') := by
  change (let va := st.slots.getD a.toNat .unk; let vb := st.slots.getD b.toNat .unk
    if mask == 0xffffffffffffffff then
      match va, vb with
      | .inv eBase, .byteOff w idx off? off32 | .byteOff w idx off? off32, .inv eBase =>
        st.setSlot d (.ptrAddr w idx { base := eBase, off? := off?, off32 := off32, disp := 0 })
      | .inv eA, .inv (.slot sB) =>
        if sB == sIdx && eA != .slot sIdx then st.setSlot d (.offIdx sIdx (some eA) false) else none
      | .inv (.slot sA), .inv eB =>
        if sA == sIdx && eB != .slot sIdx then st.setSlot d (.offIdx sIdx (some eB) false) else none
      | _, _ => none
    else if mask == 0xffffffff then
      match va, vb with
      | .inv eA, .inv (.slot sB) =>
        if sB == sIdx && eA != .slot sIdx then st.setSlot d (.offIdx sIdx (some eA) true) else none
      | .inv (.slot sA), .inv eB =>
        if sA == sIdx && eB != .slot sIdx then st.setSlot d (.offIdx sIdx (some eB) true) else none
      | _, _ => none
    else none) = some st' at h
  have doOff : ∀ (off32 : Bool) (s1 s2 : Slot) (eO : InvExpr) (sI : Slot),
      mask = (if off32 then 0xffffffff else 0xffffffffffffffff) →
      (s1 = a ∧ s2 = b ∨ s1 = b ∧ s2 = a) →
      st.slots.getD s1.toNat .unk = .inv eO →
      st.slots.getD s2.toNat .unk = .inv (.slot sI) →
      (if (sI == sIdx && eO != .slot sIdx) = true
        then st.setSlot d (.offIdx sIdx (some eO) off32) else none) = some st' →
      ∃ (o32 : Bool) (x y : Slot) (e : InvExpr),
        mask = (if o32 then 0xffffffff else 0xffffffffffffffff) ∧
        (x = a ∧ y = b ∨ x = b ∧ y = a) ∧
        st.slots.getD x.toNat .unk = .inv e ∧
        st.slots.getD y.toNat .unk = .inv (.slot sIdx) ∧
        st.setSlot d (.offIdx sIdx (some e) o32) = some st' :=
    fun off32 s1 s2 eO sI hm hor h1 h2 hs => by
      obtain ⟨hc, hset⟩ := bit_ite_opt hs
      exact bit_ba2 hc fun hsi _ => by
        rw [beq_iff_eq.mp hsi] at h2; exact ⟨off32, s1, s2, eO, hm, hor, h1, h2, hset⟩
  by_cases hm64 : (mask == 0xffffffffffffffff) = true
  · rw [ite_eq_left hm64] at h; have hm := beq_iff_eq.mp hm64
    cases hva : st.slots.getD a.toNat .unk with
    | inv eA =>
      rw [hva] at h
      cases hvb : st.slots.getD b.toNat .unk with
      | inv eB =>
        rw [hvb] at h
        cases eB with
        | slot sB =>
          dsimp only at h; exact Or.inr (doOff false a b eA sB hm (Or.inl ⟨rfl, rfl⟩) hva hvb h)
        | _ =>
          cases eA with
          | slot sA =>
            dsimp only at h
            exact Or.inr (doOff false b a _ sA hm (Or.inr ⟨rfl, rfl⟩) hvb hva h)
          | _ => dsimp only at h; cases h
      | byteOff w idx off? off32 =>
        rw [hvb] at h; dsimp only at h
        exact Or.inl ⟨hm, a, b, eA, w, idx, off?, off32, Or.inl ⟨rfl, rfl⟩, hva, hvb, h⟩
      | _ => rw [hvb] at h; cases h
    | byteOff w idx off? off32 =>
      rw [hva] at h
      cases hvb : st.slots.getD b.toNat .unk with
      | inv eB =>
        rw [hvb] at h; dsimp only at h
        exact Or.inl ⟨hm, b, a, eB, w, idx, off?, off32, Or.inr ⟨rfl, rfl⟩, hvb, hva, h⟩
      | _ => rw [hvb] at h; cases h
    | _ => rw [hva] at h; cases h
  · rw [ite_eq_right hm64] at h
    by_cases hm32 : (mask == 0xffffffff) = true
    · rw [ite_eq_left hm32] at h; have hm := beq_iff_eq.mp hm32
      cases hva : st.slots.getD a.toNat .unk with
      | inv eA =>
        rw [hva] at h
        cases hvb : st.slots.getD b.toNat .unk with
        | inv eB =>
          rw [hvb] at h
          cases eB with
          | slot sB =>
            dsimp only at h; exact Or.inr (doOff true a b eA sB hm (Or.inl ⟨rfl, rfl⟩) hva hvb h)
          | _ =>
            cases eA with
            | slot sA =>
              dsimp only at h
              exact Or.inr (doOff true b a _ sA hm (Or.inr ⟨rfl, rfl⟩) hvb hva h)
            | _ => dsimp only at h; cases h
        | _ => rw [hvb] at h; cases h
      | _ => rw [hva] at h; cases h
    · rw [ite_eq_right hm32] at h; cases h

private theorem bit_addI_elim {fe ss : Nat} {sIdx d a : Slot} {imm mask : UInt64}
    {st st' : BitSymState} (h : stepBitSym fe ss sIdx st (.addI d a imm mask) = some st') :
    (imm = 1 ∧ (mask = 0xffffffffffffffff ∨ mask = 0xffffffff) ∧
      st.slots.getD a.toNat .unk = .inv (.slot sIdx) ∧
      st.setSlot d (.nextIdx sIdx (mask == 0xffffffff)) = some st') ∨
    (mask = 0xffffffffffffffff ∧ ∃ w idx addr,
      st.slots.getD a.toNat .unk = .ptrAddr w idx addr ∧
      st.setSlot d (.ptrAddr w idx { addr with disp := addr.disp + imm }) = some st') ∨
    (∃ e, st.slots.getD a.toNat .unk = .inv e ∧
      st.setSlot d (.inv (.addI e imm mask)) = some st') := by
  change (if imm == 1 && (mask == 0xffffffffffffffff || mask == 0xffffffff) then
      match st.slots.getD a.toNat .unk with
      | .inv (.slot idx) =>
        if idx == sIdx then st.setSlot d (.nextIdx idx (mask == 0xffffffff))
        else st.setSlot d (.inv (.addI (.slot idx) imm mask))
      | .inv e => st.setSlot d (.inv (.addI e imm mask))
      | _ => none
    else if mask == 0xffffffffffffffff then
      match st.slots.getD a.toNat .unk with
      | .ptrAddr w idx addr => st.setSlot d (.ptrAddr w idx { addr with disp := addr.disp + imm })
      | .inv (.slot idx) =>
        if idx != sIdx then st.setSlot d (.inv (.addI (.slot idx) imm mask)) else none
      | .inv e => st.setSlot d (.inv (.addI e imm mask))
      | _ => none
    else
      match st.slots.getD a.toNat .unk with
      | .inv (.slot idx) =>
        if idx != sIdx then st.setSlot d (.inv (.addI (.slot idx) imm mask)) else none
      | .inv e => st.setSlot d (.inv (.addI e imm mask))
      | _ => none) = some st' at h
  by_cases hinc : (imm == 1 && (mask == 0xffffffffffffffff || mask == 0xffffffff)) = true
  · rw [ite_eq_left hinc] at h
    refine bit_ba2 hinc fun hi1 hmOr => ?_
    have hm := ((Bool.or_eq_true _ _).mp hmOr).imp beq_iff_eq.mp beq_iff_eq.mp
    cases hv : st.slots.getD a.toNat .unk with
    | inv e =>
      rw [hv] at h
      cases e with
      | slot idx =>
        dsimp only at h
        by_cases hiq : (idx == sIdx) = true
        · rw [ite_eq_left hiq] at h; cases beq_iff_eq.mp hiq
          exact Or.inl ⟨beq_iff_eq.mp hi1, hm, rfl, h⟩
        · rw [ite_eq_right hiq] at h; exact Or.inr (Or.inr ⟨_, rfl, h⟩)
      | _ => dsimp only at h; exact Or.inr (Or.inr ⟨_, rfl, h⟩)
    | _ => rw [hv] at h; cases h
  · rw [ite_eq_right hinc] at h
    by_cases hm64 : (mask == 0xffffffffffffffff) = true
    · rw [ite_eq_left hm64] at h
      cases hv : st.slots.getD a.toNat .unk with
      | inv e =>
        rw [hv] at h
        cases e with
        | slot idx =>
          dsimp only at h; obtain ⟨_, hs⟩ := bit_ite_opt h; exact Or.inr (Or.inr ⟨_, rfl, hs⟩)
        | _ => dsimp only at h; exact Or.inr (Or.inr ⟨_, rfl, h⟩)
      | ptrAddr w idx addr =>
        rw [hv] at h; dsimp only at h
        exact Or.inr (Or.inl ⟨beq_iff_eq.mp hm64, w, idx, addr, rfl, h⟩)
      | _ => rw [hv] at h; cases h
    · rw [ite_eq_right hm64] at h
      cases hv : st.slots.getD a.toNat .unk with
      | inv e =>
        rw [hv] at h
        cases e with
        | slot idx =>
          dsimp only at h; obtain ⟨_, hs⟩ := bit_ite_opt h; exact Or.inr (Or.inr ⟨_, rfl, hs⟩)
        | _ => dsimp only at h; exact Or.inr (Or.inr ⟨_, rfl, h⟩)
      | _ => rw [hv] at h; cases h

private theorem bit_mulI_elim {fe ss : Nat} {sIdx d a : Slot} {imm mask : UInt64}
    {st st' : BitSymState} (h : stepBitSym fe ss sIdx st (.mulI d a imm mask) = some st') :
    (mask = 0xffffffffffffffff ∧ (imm = 4 ∨ imm = 8) ∧
      let w : MemWidth := if imm == 4 then .w4 else .w8
      (st.slots.getD a.toNat .unk = .inv (.slot sIdx) ∧
        st.setSlot d (.byteOff w sIdx none false) = some st') ∨
      (∃ idx off? off32, st.slots.getD a.toNat .unk = .offIdx idx off? off32 ∧
        st.setSlot d (.byteOff w idx off? off32) = some st')) ∨
    (∃ e, st.slots.getD a.toNat .unk = .inv e ∧
      st.setSlot d (.inv (.mulI e imm mask)) = some st') := by
  change (if mask == 0xffffffffffffffff && (imm == 4 || imm == 8) then
      let w : MemWidth := if imm == 4 then .w4 else .w8
      match st.slots.getD a.toNat .unk with
      | .inv (.slot idx) =>
        if idx == sIdx then st.setSlot d (.byteOff w idx none false)
        else st.setSlot d (.inv (.mulI (.slot idx) imm mask))
      | .offIdx idx off? off32 => st.setSlot d (.byteOff w idx off? off32)
      | .inv e => st.setSlot d (.inv (.mulI e imm mask))
      | _ => none
    else
      match st.slots.getD a.toNat .unk with
      | .inv (.slot idx) =>
        if idx != sIdx then st.setSlot d (.inv (.mulI (.slot idx) imm mask)) else none
      | .inv e => st.setSlot d (.inv (.mulI e imm mask))
      | _ => none) = some st' at h
  by_cases hsc : (mask == 0xffffffffffffffff && (imm == 4 || imm == 8)) = true
  · rw [ite_eq_left hsc] at h
    refine bit_ba2 hsc fun hm hiOr => ?_
    have hi := ((Bool.or_eq_true _ _).mp hiOr).imp beq_iff_eq.mp beq_iff_eq.mp
    cases hv : st.slots.getD a.toNat .unk with
    | inv e =>
      rw [hv] at h
      cases e with
      | slot idx =>
        dsimp only at h
        by_cases hiq : (idx == sIdx) = true
        · rw [ite_eq_left hiq] at h; cases beq_iff_eq.mp hiq
          exact Or.inl ⟨beq_iff_eq.mp hm, hi, Or.inl ⟨rfl, h⟩⟩
        · rw [ite_eq_right hiq] at h; exact Or.inr ⟨_, rfl, h⟩
      | _ => dsimp only at h; exact Or.inr ⟨_, rfl, h⟩
    | offIdx idx off? off32 =>
      rw [hv] at h; dsimp only at h
      exact Or.inl ⟨beq_iff_eq.mp hm, hi, Or.inr ⟨idx, off?, off32, rfl, h⟩⟩
    | _ => rw [hv] at h; cases h
  · rw [ite_eq_right hsc] at h
    cases hv : st.slots.getD a.toNat .unk with
    | inv e =>
      rw [hv] at h
      cases e with
      | slot idx => dsimp only at h; obtain ⟨_, hs⟩ := bit_ite_opt h; exact Or.inr ⟨_, rfl, hs⟩
      | _ => dsimp only at h; exact Or.inr ⟨_, rfl, h⟩
    | _ => rw [hv] at h; cases h

private theorem bit_trunc_elim {fe ss : Nat} {sIdx d a : Slot} {mask : UInt64}
    {st st' : BitSymState} (h : stepBitSym fe ss sIdx st (.trunc d a mask) = some st') :
    (∃ w src, mask = w.loadMask ∧ st.slots.getD a.toNat .unk = .loaded w src ∧
      st.setSlot d (.loaded w src) = some st') ∨
    (∃ bop src m, mask = 0xffffffffffffffff ∧
      st.slots.getD a.toNat .unk = .bitUnaryVal .w8 bop src m ∧
      st.setSlot d (.bitUnaryVal .w8 bop src m) = some st') ∨
    (∃ w bop sA sB, mask = w.loadMask ∧
      st.slots.getD a.toNat .unk = .bitBinaryVal w bop sA sB ∧
      st.setSlot d (.bitBinaryVal w bop sA sB) = some st') := by
  change (match st.slots.getD a.toNat .unk with
    | .loaded w src => if mask == w.loadMask then st.setSlot d (.loaded w src) else none
    | .bitUnaryVal .w8 op src m =>
      if mask == 0xffffffffffffffff then st.setSlot d (.bitUnaryVal .w8 op src m) else none
    | .bitBinaryVal w op sA sB =>
      if mask == w.loadMask then st.setSlot d (.bitBinaryVal w op sA sB) else none
    | _ => none) = some st' at h
  cases hv : st.slots.getD a.toNat .unk with
  | loaded w src =>
    rw [hv] at h; dsimp only at h
    obtain ⟨hm, hs⟩ := bit_ite_opt h; exact Or.inl ⟨w, src, beq_iff_eq.mp hm, rfl, hs⟩
  | bitUnaryVal w bop src m =>
    rw [hv] at h
    cases w with
    | w8 =>
      dsimp only at h; obtain ⟨hm, hs⟩ := bit_ite_opt h
      exact Or.inr (Or.inl ⟨bop, src, m, beq_iff_eq.mp hm, rfl, hs⟩)
    | _ => dsimp only at h; cases h
  | bitBinaryVal w bop sA sB =>
    rw [hv] at h; dsimp only at h; obtain ⟨hm, hs⟩ := bit_ite_opt h
    exact Or.inr (Or.inr ⟨w, bop, sA, sB, beq_iff_eq.mp hm, rfl, hs⟩)
  | _ => rw [hv] at h; cases h

private theorem bit_shlI_elim {fe ss : Nat} {sIdx d a : Slot} {amt : UInt8} {mask : UInt64}
    {st st' : BitSymState} (h : stepBitSym fe ss sIdx st (.shlI d a amt mask) = some st') :
    mask = 0xffffffffffffffff ∧ ∃ w : MemWidth, amt = w.shift ∧
      ((st.slots.getD a.toNat .unk = .inv (.slot sIdx) ∧
        st.setSlot d (.byteOff w sIdx none false) = some st') ∨
       (∃ idx off? off32, st.slots.getD a.toNat .unk = .offIdx idx off? off32 ∧
        st.setSlot d (.byteOff w idx off? off32) = some st')) := by
  change (if mask == 0xffffffffffffffff then
      let w? : Option MemWidth :=
        if amt == 2 then some .w4 else if amt == 3 then some .w8 else none
      match w? with
      | none => none
      | some w =>
        match st.slots.getD a.toNat .unk with
        | .inv (.slot idx) =>
          if idx == sIdx then st.setSlot d (.byteOff w idx none false) else none
        | .offIdx idx off? off32 => st.setSlot d (.byteOff w idx off? off32)
        | _ => none
    else none) = some st' at h
  obtain ⟨hm, h⟩ := bit_ite_opt h
  have hw : ∃ w : MemWidth, amt = w.shift ∧
      (match st.slots.getD a.toNat .unk with
       | .inv (.slot idx) => if idx == sIdx then st.setSlot d (.byteOff w idx none false) else none
       | .offIdx idx off? off32 => st.setSlot d (.byteOff w idx off? off32)
       | _ => none) = some st' := by
    by_cases h2 : (amt == 2) = true
    · rw [ite_eq_left h2] at h; exact ⟨.w4, beq_iff_eq.mp h2, h⟩
    · rw [ite_eq_right h2] at h
      by_cases h3 : (amt == 3) = true
      · rw [ite_eq_left h3] at h; exact ⟨.w8, beq_iff_eq.mp h3, h⟩
      · rw [ite_eq_right h3] at h; cases h
  obtain ⟨w, rfl, h'⟩ := hw
  refine ⟨beq_iff_eq.mp hm, w, rfl, ?_⟩
  cases hv : st.slots.getD a.toNat .unk with
  | inv e =>
    rw [hv] at h'
    cases e with
    | slot idx =>
      dsimp only at h'; obtain ⟨hiq, hs⟩ := bit_ite_opt h'
      cases beq_iff_eq.mp hiq; exact Or.inl ⟨rfl, hs⟩
    | _ => dsimp only at h'; cases h'
  | offIdx idx off? off32 =>
    rw [hv] at h'; dsimp only at h'; exact Or.inr ⟨idx, off?, off32, rfl, h'⟩
  | _ => rw [hv] at h'; dsimp only at h'; cases h'

private theorem bit_subI_elim {fe ss : Nat} {sIdx d a : Slot} {imm mask : UInt64}
    {st st' : BitSymState} (h : stepBitSym fe ss sIdx st (.subI d a imm mask) = some st') :
    ∃ e, st.slots.getD a.toNat .unk = .inv e ∧
      st.setSlot d (.inv (.subI e imm mask)) = some st' := by
  change (match st.slots.getD a.toNat .unk with
    | .inv (.slot idx) =>
      if idx != sIdx then st.setSlot d (.inv (.subI (.slot idx) imm mask)) else none
    | .inv e => st.setSlot d (.inv (.subI e imm mask))
    | _ => none) = some st' at h
  cases hv : st.slots.getD a.toNat .unk with
  | inv e =>
    rw [hv] at h
    cases e with
    | slot idx => dsimp only at h; obtain ⟨_, hs⟩ := bit_ite_opt h; exact ⟨_, rfl, hs⟩
    | _ => dsimp only at h; exact ⟨_, rfl, h⟩
  | _ => rw [hv] at h; cases h

private theorem stepBitBinOp_elim {bop : BitOp} {st st' : BitSymState} {d a b : Slot}
    (hb : stepBitBinOp bop st d a b = some st') :
    (∃ w src mask, st.slots.getD a.toNat .unk = .loaded w src ∧
      st.slots.getD b.toNat .unk = .inv mask ∧
      st.setSlot d (.bitUnaryVal w bop src mask) = some st') ∨
    (∃ w src mask, st.slots.getD a.toNat .unk = .inv mask ∧
      st.slots.getD b.toNat .unk = .loaded w src ∧
      st.setSlot d (.bitUnaryVal w bop src mask) = some st') ∨
    (∃ w srcA srcB, st.slots.getD a.toNat .unk = .loaded w srcA ∧
      st.slots.getD b.toNat .unk = .loaded w srcB ∧
      st.setSlot d (.bitBinaryVal w bop srcA srcB) = some st') := by
  unfold stepBitBinOp at hb
  obtain ⟨_, hb⟩ := bit_ite_false_opt hb
  cases hva : st.slots.getD a.toNat .unk with
  | inv mask =>
    rw [hva] at hb
    cases hvb : st.slots.getD b.toNat .unk with
    | loaded w src =>
      rw [hvb] at hb; dsimp only at hb; exact Or.inr (Or.inl ⟨w, src, mask, rfl, rfl, hb⟩)
    | _ => rw [hvb] at hb; cases hb
  | loaded w src =>
    rw [hva] at hb
    cases hvb : st.slots.getD b.toNat .unk with
    | inv mask => rw [hvb] at hb; dsimp only at hb; exact Or.inl ⟨w, src, mask, rfl, rfl, hb⟩
    | loaded wB srcB =>
      rw [hvb] at hb; dsimp only at hb; obtain ⟨hw, hs⟩ := bit_ite_opt hb
      cases memWidth_eq_of_beq hw; exact Or.inr (Or.inr ⟨w, src, srcB, rfl, rfl, hs⟩)
    | _ => rw [hvb] at hb; cases hb
  | _ => rw [hva] at hb; cases hb

private theorem stepBitImmOp_elim {bop : BitOp} {st st' : BitSymState} {d a : Slot} {imm : UInt64}
    (hb : stepBitImmOp bop st d a imm = some st') :
    ∃ w src, st.slots.getD a.toNat .unk = .loaded w src ∧
      st.setSlot d (.bitUnaryVal w bop src (.const imm)) = some st' := by
  unfold stepBitImmOp at hb
  obtain ⟨_, hb⟩ := bit_ite_false_opt hb
  cases hva : st.slots.getD a.toNat .unk with
  | loaded w src => rw [hva] at hb; dsimp only at hb; exact ⟨w, src, rfl, hb⟩
  | _ => rw [hva] at hb; cases hb

private theorem stepBitStore_elim {sIdx : Slot} {st st' : BitSymState} {w : MemWidth}
    {dstIdx : Slot} {dstAddr : BitAddrSpec} {vSlot : Slot}
    (hst : stepBitStore sIdx st w dstIdx dstAddr vSlot = some st') :
    st.stored = false ∧ st.scanned = false ∧ dstIdx = sIdx ∧
    ∃ op : MemBitOp,
      st' = { st with stored := true, width? := some w, dstAddr? := some dstAddr, op? := some op } ∧
      ((∃ src, op = .memcpy src ∧ st.slots.getD vSlot.toNat .unk = .loaded w src) ∨
       (∃ bop src mask, op = .bitUnary bop src mask ∧
         st.slots.getD vSlot.toNat .unk = .bitUnaryVal w bop src mask) ∨
       (∃ bop srcA srcB, op = .bitBinary bop srcA srcB ∧
         st.slots.getD vSlot.toNat .unk = .bitBinaryVal w bop srcA srcB)) := by
  unfold stepBitStore at hst
  obtain ⟨hc, hst⟩ := bit_ite_false_opt hst
  obtain ⟨hstF, hscF, hneF⟩ := bit_or3_false_elim hc
  have hdi : dstIdx = sIdx := by
    by_cases h : dstIdx = sIdx; exact h; rw [bne_iff_ne.mpr h] at hneF; cases hneF
  refine ⟨hstF, hscF, hdi, ?_⟩
  cases hv : st.slots.getD vSlot.toNat .unk with
  | loaded w' src =>
    rw [hv] at hst; dsimp only at hst
    by_cases hw : (w' == w) = true
    · rw [ite_eq_left hw] at hst; cases memWidth_eq_of_beq hw; injection hst with e
      exact ⟨.memcpy src, e.symm, Or.inl ⟨src, rfl, rfl⟩⟩
    · rw [ite_eq_right hw] at hst; cases hst
  | bitUnaryVal w' bop src mask =>
    rw [hv] at hst; dsimp only at hst
    by_cases hw : (w' == w) = true
    · rw [ite_eq_left hw] at hst; cases memWidth_eq_of_beq hw; injection hst with e
      exact ⟨.bitUnary bop src mask, e.symm, Or.inr (Or.inl ⟨bop, src, mask, rfl, rfl⟩)⟩
    · rw [ite_eq_right hw] at hst; cases hst
  | bitBinaryVal w' bop srcA srcB =>
    rw [hv] at hst; dsimp only at hst
    by_cases hw : (w' == w) = true
    · rw [ite_eq_left hw] at hst; cases memWidth_eq_of_beq hw; injection hst with e
      exact ⟨.bitBinary bop srcA srcB, e.symm, Or.inr (Or.inr ⟨bop, srcA, srcB, rfl, rfl⟩)⟩
    · rw [ite_eq_right hw] at hst; cases hst
  | _ => rw [hv] at hst; cases hst

private theorem stepBitScanBranch_elim {fe ss : Nat} {st st' : BitSymState} {w : MemWidth}
    {pred : BitScanPred} {arr : BitAddrSpec} {arg : InvExpr} {tgtPc : UInt32}
    (hsc : stepBitScanBranch fe ss st w pred arr arg tgtPc = some st') :
    st.stored = false ∧ st.scanned = false ∧ fe ≤ tgtPc.toNat ∧
    st' = { st with
      scanned := true, width? := some w, dstAddr? := none,
      op? := some (.bitScan pred arr arg (tgtPc.toNat - fe)) } := by
  unfold stepBitScanBranch at hsc
  obtain ⟨hc, hsc⟩ := bit_ite_false_opt hsc
  obtain ⟨hstF, hscF, hltF⟩ := bit_or3_false_elim hc
  have hle : fe ≤ tgtPc.toNat := Nat.le_of_not_lt (of_decide_eq_false hltF)
  obtain ⟨_, hs⟩ := bit_ite_opt_p hsc
  exact ⟨hstF, hscF, hle, (Option.some.inj hs).symm⟩

private theorem bit_trunc_mask_op {w : MemWidth} {bop : BitOp} {mem0 : ByteArray}
    {aA aB : USize} {hfitA : aA.toNat + w.bytes ≤ mem0.size}
    {hfitB : aB.toNat + w.bytes ≤ mem0.size} {hmem0 : mem0.size < USize.size} :
    evalBitOp bop (loadWidthBA w mem0 aA hfitA hmem0)
      (loadWidthBA w mem0 aB hfitB hmem0) &&& w.loadMask =
      evalBitOp bop (loadWidthBA w mem0 aA hfitA hmem0) (loadWidthBA w mem0 aB hfitB hmem0) := by
  have h1 := loadWidthBA_mask hfitA hmem0; have h2 := loadWidthBA_mask hfitB hmem0
  cases bop <;> dsimp only [evalBitOp] <;> apply UInt64.toNat.inj <;>
    simp only [UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_xor] <;>
    apply Nat.eq_of_testBit_eq <;> intro bit <;>
    have t1 := congrArg (fun x => x.toNat.testBit bit) h1 <;>
    have t2 := congrArg (fun x => x.toNat.testBit bit) h2 <;>
    simp only [UInt64.toNat_and, Nat.testBit_and] at t1 t2 <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases hmb : w.loadMask.toNat.testBit bit <;> rw [hmb] at t1 t2 <;>
      simp only [Bool.and_false, Bool.and_true] at t1 t2 ⊢
  all_goals try rw [← t1]
  all_goals try rw [← t2]
  all_goals rfl

/-! ## 1. Register, Arithmetic & Bitwise Step Lemmas -/

private theorem exec_bit_addM_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {d a b : Slot} {mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .addM d a b mask)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st (.addM d a b mask) = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  have goAdd : ∀ {sv}, a.toNat < ns → b.toNat < ns → st.setSlot d sv = some st' →
      BitSymValSem ns sIdx hi0 mem0 hmem0 sv ((getSlotD hi a + getSlotD hi b) &&& mask) →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun haLt hbLt hset hsem =>
    bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hset hsem
      ⟨slotOk_of_lt hnsHi (bitSetSlot_props hszSt hset).1,
       slotOk_of_lt hnsHi haLt, slotOk_of_lt hnsHi hbLt⟩
      (fun _ _ hhi' => by
        dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi',
          ← getSlotD_eq (slotOk_of_lt hnsHi hbLt) hhi'])
  rcases bit_addM_elim hstep with
    ⟨hmEq, s1, s2, eB, w, idx, off?, off32, hor, h1, h2, hset⟩ |
    ⟨off32, s1, s2, eO, hmEq, hor, h1, h2, hset⟩
  · have h1L := bit_slot_lt hinv h1 (by intro h; cases h)
    have h2L := bit_slot_lt hinv h2 (by intro h; cases h)
    have hS1 := hinv.sem s1 h1L; rw [h1] at hS1
    have hS2 := hinv.sem s2 h2L; rw [h2] at hS2
    have hab : a.toNat < ns ∧ b.toNat < ns ∧
        getSlotD hi a + getSlotD hi b = getSlotD hi s1 + getSlotD hi s2 := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1L, h2L, rfl⟩
      · exact ⟨h2L, h1L, UInt64.add_comm ..⟩
    refine goAdd hab.1 hab.2.1 hset ?_; rw [hmEq, u64_and_all1, hab.2.2]
    cases off? with
    | none =>
      exact ⟨hS2.1, ⟨hS1.1, fun _ h => by cases h⟩, by
        unfold evalBitAddrD evalBitAddr; dsimp only; rw [hS1.2, hS2.2]; dsimp only
        rw [UInt64.add_zero]⟩
    | some eO =>
      obtain ⟨hidxL, heO, o, hoE, hv2⟩ := hS2
      exact ⟨hidxL, ⟨hS1.1, fun _ h => by cases h; exact heO⟩, by
        unfold evalBitAddrD evalBitAddr; dsimp only; rw [hS1.2, hoE]; dsimp only
        rw [hv2, UInt64.add_zero]⟩
  · have h1L := bit_slot_lt hinv h1 (by intro h; cases h)
    have h2L := bit_slot_lt hinv h2 (by intro h; cases h)
    have hS1 := hinv.sem s1 h1L; rw [h1] at hS1
    have hS2 := hinv.sem s2 h2L; rw [h2] at hS2
    have hv2 := invSlot_val hS2
    have hab : a.toNat < ns ∧ b.toNat < ns ∧
        getSlotD hi a + getSlotD hi b = getSlotD hi s1 + getSlotD hi0 sIdx := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1L, h2L, by rw [hv2]⟩
      · exact ⟨h2L, h1L, by rw [UInt64.add_comm, hv2]⟩
    refine goAdd hab.1 hab.2.1 hset ⟨hS2.1, hS1.1, getSlotD hi s1, hS1.2, ?_⟩
    rw [hab.2.2, hmEq]; cases off32
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, u64_and_all1]
    · rfl

private theorem exec_bit_addI_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {d a : Slot} {imm mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .addI d a imm mask)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st (.addI d a imm mask) = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  have goAI : ∀ {sv}, a.toNat < ns → st.setSlot d sv = some st' →
      BitSymValSem ns sIdx hi0 mem0 hmem0 sv ((getSlotD hi a + imm) &&& mask) →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun haLt hset hsem =>
    bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hset hsem
      ⟨slotOk_of_lt hnsHi (bitSetSlot_props hszSt hset).1, slotOk_of_lt hnsHi haLt⟩
      (fun _ _ hhi' => by
        dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi'])
  rcases bit_addI_elim hstep with
    ⟨rfl, hm, hv, hset⟩ | ⟨hmEq, w, idx, addr, hv, hset⟩ | ⟨e, hv, hset⟩
  · have haLt := bit_slot_lt hinv hv (by intro h; cases h)
    have hA := hinv.sem a haLt; rw [hv] at hA
    have hstepEq : (getSlotD hi0 sIdx + 1) &&& mask =
        stepMemIdx (mask == 0xffffffff) (getSlotD hi0 sIdx) := by
      rcases hm with rfl | rfl; · unfold stepMemIdx; rw [u64_and_all1]; rfl
      · rfl
    exact goAI haLt hset ⟨hA.1, by rw [invSlot_val hA, hstepEq]⟩
  · have haLt := bit_slot_lt hinv hv (by intro h; cases h)
    have hA := hinv.sem a haLt; rw [hv] at hA
    exact goAI haLt hset
      ⟨hA.1, hA.2.1, by rw [hmEq, u64_and_all1]; exact evalBitAddrD_add_disp hA.2.2⟩
  · have haLt := bit_slot_lt hinv hv (by intro h; cases h)
    have hA := hinv.sem a haLt; rw [hv] at hA
    exact goAI haLt hset ⟨hA.1, evalInvD_addI hA.2⟩

private theorem exec_bit_mulI_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {d a : Slot} {imm mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .mulI d a imm mask)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st (.mulI d a imm mask) = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  have goMul : ∀ {sv}, a.toNat < ns → st.setSlot d sv = some st' →
      BitSymValSem ns sIdx hi0 mem0 hmem0 sv ((getSlotD hi a * imm) &&& mask) →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun haLt hset hsem =>
    bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hset hsem
      ⟨slotOk_of_lt hnsHi (bitSetSlot_props hszSt hset).1, slotOk_of_lt hnsHi haLt⟩
      (fun _ _ hhi' => by
        dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi'])
  rcases bit_mulI_elim hstep with ⟨rfl, himm, hcases⟩ | ⟨e, hv, hset⟩
  · let w : MemWidth := if imm == 4 then .w4 else .w8
    have hmulSh : ∀ x : UInt64, (x * imm) &&& 0xffffffffffffffff = x <<< w.shift.toUInt64 := by
      intro x; rw [u64_and_all1]; rcases himm with rfl | rfl
      · exact u64_mul4_eq_shl2 x
      · exact u64_mul8_eq_shl3 x
    rcases hcases with ⟨hv, hset⟩ | ⟨idx, off?, off32, hv, hset⟩
    · have haLt := bit_slot_lt hinv hv (by intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      exact goMul haLt hset ⟨hA.1, by rw [hmulSh, invSlot_val hA]⟩
    · have haLt := bit_slot_lt hinv hv (by intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      exact goMul haLt hset (by
        rw [hmulSh]; cases off? with
        | none => exact ⟨hA.1, by rw [hA.2]⟩
        | some _ => obtain ⟨h1, h2, o, h3, h4⟩ := hA; exact ⟨h1, h2, o, h3, by rw [h4]⟩)
  · have haLt := bit_slot_lt hinv hv (by intro h; cases h)
    have hA := hinv.sem a haLt; rw [hv] at hA
    exact goMul haLt hset ⟨hA.1, evalInvD_mulI hA.2⟩

private theorem exec_bit_trunc_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {d a : Slot} {mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .trunc d a mask)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st (.trunc d a mask) = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  have goTr : ∀ {sv}, a.toNat < ns → st.setSlot d sv = some st' →
      BitSymValSem ns sIdx hi0 mem0 hmem0 sv (getSlotD hi a &&& mask) →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun haLt hset hsem =>
    bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hset hsem
      ⟨slotOk_of_lt hnsHi (bitSetSlot_props hszSt hset).1, slotOk_of_lt hnsHi haLt⟩
      (fun _ _ hhi' => by
        dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi'])
  rcases bit_trunc_elim hstep with
    ⟨w, src, hmEq, hv, hset⟩ | ⟨bop, src, m, hmEq, hv, hset⟩ | ⟨w, bop, sA, sB, hmEq, hv, hset⟩
  · have haLt := bit_slot_lt hinv hv (by intro h; cases h)
    have hA := hinv.sem a haLt; rw [hv] at hA; obtain ⟨aS, hAE, hfitA, hvA⟩ := hA
    exact goTr haLt hset ⟨aS, hAE, hfitA, by rw [hvA, hmEq, loadWidthBA_mask]⟩
  · have haLt := bit_slot_lt hinv hv (by intro h; cases h)
    have hA := hinv.sem a haLt; rw [hv] at hA; obtain ⟨aS, mV, hAE, hmE, hfitA, hvA⟩ := hA
    exact goTr haLt hset ⟨aS, mV, hAE, hmE, hfitA, by rw [hmEq, u64_and_all1, hvA]⟩
  · have haLt := bit_slot_lt hinv hv (by intro h; cases h)
    have hA := hinv.sem a haLt; rw [hv] at hA; obtain ⟨aA, aB, hAE, hBE, hfitA, hfitB, hvA⟩ := hA
    exact goTr haLt hset ⟨aA, aB, hAE, hBE, hfitA, hfitB, by rw [hvA, hmEq, bit_trunc_mask_op]⟩

private theorem exec_bit_shlI_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {d a : Slot} {amt : UInt8} {mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .shlI d a amt mask)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st (.shlI d a amt mask) = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  obtain ⟨hmEq, w, rfl, hcases⟩ := bit_shlI_elim hstep
  have goShl : ∀ {sv}, a.toNat < ns → st.setSlot d sv = some st' →
      BitSymValSem ns sIdx hi0 mem0 hmem0 sv (getSlotD hi a <<< w.shift.toUInt64) →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun haLt hset hsem =>
    bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hset hsem
      ⟨slotOk_of_lt hnsHi (bitSetSlot_props hszSt hset).1, slotOk_of_lt hnsHi haLt⟩
      (fun _ _ hhi' => by
        dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hmEq, u64_and_all1])
  rcases hcases with ⟨hv, hset⟩ | ⟨idx, off?, off32, hv, hset⟩
  · have haLt := bit_slot_lt hinv hv (by intro h; cases h)
    have hA := hinv.sem a haLt; rw [hv] at hA
    exact goShl haLt hset ⟨hA.1, by rw [invSlot_val hA]⟩
  · have haLt := bit_slot_lt hinv hv (by intro h; cases h)
    have hA := hinv.sem a haLt; rw [hv] at hA
    exact goShl haLt hset (by
      cases off? with
      | none => exact ⟨hA.1, by rw [hA.2]⟩
      | some _ => obtain ⟨h1, h2, o, h3, h4⟩ := hA; exact ⟨h1, h2, o, h3, by rw [h4]⟩)

private theorem exec_bit_subI_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {d a : Slot} {imm mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .subI d a imm mask)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st (.subI d a imm mask) = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  obtain ⟨e, hv, hset⟩ := bit_subI_elim hstep
  have haLt := bit_slot_lt hinv hv (by intro h; cases h)
  have hA := hinv.sem a haLt; rw [hv] at hA
  exact bitSymInv_reg_step (v := (getSlotD hi a - imm) &&& mask) hns hhi0 hpc hcode rfl hinv hset
    ⟨hA.1, evalInvD_subI hA.2⟩
    ⟨slotOk_of_lt hnsHi (bitSetSlot_props hszSt hset).1, slotOk_of_lt hnsHi haLt⟩
    (fun _ _ hhi' => by
      dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi'])

private theorem exec_bit_binop_step {P : Prog} {ns : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {bop : BitOp} {d a b : Slot} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinsEq : ins = (match bop with
      | .and => .and d a b | .or => .or d a b | .xor => .xor d a b))
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hb : stepBitBinOp bop st d a b = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  have hcr : isCallOrRet ins = false := by subst hinsEq; cases bop <;> rfl
  have goBin : ∀ {sv}, a.toNat < ns → b.toNat < ns → st.setSlot d sv = some st' →
      BitSymValSem ns sIdx hi0 mem0 hmem0 sv (evalBitOp bop (getSlotD hi a) (getSlotD hi b)) →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun haLt hbLt hset hsem => by
    have hd := slotOk_of_lt hnsHi (bitSetSlot_props hszSt hset).1
    subst hinsEq
    obtain ⟨hins', haux'⟩ := mkBitOp_vm (P := P) (pc := pc) (bop := bop)
      hd (slotOk_of_lt hnsHi haLt) (slotOk_of_lt hnsHi hbLt) hmem hhi
    exact bitSymInv_reg_step hns hhi0 hpc hcode hcr hinv hset hsem hins' (fun _ _ _ => haux')
  rcases stepBitBinOp_elim hb with
    ⟨w, src, mask, hva, hvb, hset⟩ | ⟨w, src, mask, hva, hvb, hset⟩ |
    ⟨w, srcA, srcB, hva, hvb, hset⟩
  · have haLt := bit_slot_lt hinv hva (by intro h; cases h)
    have hbLt := bit_slot_lt hinv hvb (by intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA; have hB := hinv.sem b hbLt; rw [hvb] at hB
    obtain ⟨addrA, haEv, hfitA, hvA⟩ := hA
    exact goBin haLt hbLt hset ⟨addrA, getSlotD hi b, haEv, hB.2, hfitA, by rw [hvA]⟩
  · have haLt := bit_slot_lt hinv hva (by intro h; cases h)
    have hbLt := bit_slot_lt hinv hvb (by intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA; have hB := hinv.sem b hbLt; rw [hvb] at hB
    obtain ⟨addrB, hbEv, hfitB, hvB⟩ := hB
    exact goBin haLt hbLt hset
      ⟨addrB, getSlotD hi a, hbEv, hA.2, hfitB, by rw [hvB, evalBitOp_comm]⟩
  · have haLt := bit_slot_lt hinv hva (by intro h; cases h)
    have hbLt := bit_slot_lt hinv hvb (by intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA; have hB := hinv.sem b hbLt; rw [hvb] at hB
    obtain ⟨aA, hAE, hfitA, hvA⟩ := hA; obtain ⟨aB, hBE, hfitB, hvB⟩ := hB
    exact goBin haLt hbLt hset ⟨aA, aB, hAE, hBE, hfitA, hfitB, by rw [hvA, hvB]⟩

private theorem exec_bit_immop_step {P : Prog} {ns : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {bop : BitOp} {d a : Slot} {imm : UInt64} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinsEq : ins = (match bop with
      | .and => .andI d a imm | .or => .orI d a imm | .xor => .xorI d a imm))
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hb : stepBitImmOp bop st d a imm = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  obtain ⟨w, src, hva, hset⟩ := stepBitImmOp_elim hb
  have haLt := bit_slot_lt hinv hva (by intro h; cases h)
  have hA := hinv.sem a haLt; rw [hva] at hA; obtain ⟨aS, hAE, hfitA, hvA⟩ := hA
  have hd := slotOk_of_lt hnsHi (bitSetSlot_props hszSt hset).1
  have ha := slotOk_of_lt hnsHi haLt; subst hinsEq
  cases bop <;>
    exact bitSymInv_reg_step (v := evalBitOp _ (getSlotD hi a) imm)
      hns hhi0 hpc hcode rfl hinv hset ⟨aS, imm, hAE, rfl, hfitA, by rw [hvA]⟩ ⟨hd, ha⟩
      (fun _ _ hhi' => by
        dsimp only [vmStep0, VM.stepSafeAux, evalBitOp]; rw [← getSlotD_eq ha hhi'])

/-! ## 2. Memory Load & Store Step Lemmas -/

private def mkLdPtrInstr (w : MemWidth) (d a : Slot) (mask : UInt64) : Instr :=
  match w with | .w4 => .ld4 d a mask | _ => .ld8 d a mask

private theorem exec_bit_mkLdPtr {P : Prog} {hi mem : ByteArray}
    {hmem : mem.size < USize.size} {hhi : hi.size < USize.size} {pc : USize}
    {w : MemWidth} {d a : Slot} {mask aVal : UInt64} {ins : Instr}
    (hw : w = .w4 ∨ w = .w8) (hinsEq : ins = mkLdPtrInstr w d a mask)
    (haEq : getSlotD hi a = aVal) (hfit : aVal.toUSize.toNat + w.bytes ≤ mem.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
      vmStep0 P pc hi mem hmem hhi ins hins =
        .next (pc + 1) (Frame.set hi d
          (loadWidthBA w mem aVal.toUSize hfit hmem &&& mask) hd hhi) mem ⟨[], [], 0, 0⟩ := by
  have ha' : (Frame.get hi a ha hhi).toUSize = aVal.toUSize :=
    congrArg UInt64.toUSize ((getSlotD_eq ha hhi).symm.trans haEq)
  rcases hw with rfl | rfl <;> subst hinsEq <;> dsimp only [mkLdPtrInstr]
  · refine ⟨⟨hd, ha, fun _ _ => memWidth_w4_fit ha' hfit⟩, ?_⟩
    dsimp only [vmStep0, VM.stepSafeAux, loadWidthBA]
    rw [ld4_off_congr ha' _ (memWidth_w4_fit rfl hfit)]
  · refine ⟨⟨hd, ha, fun _ _ => memWidth_w8_fit ha' hfit⟩, ?_⟩
    dsimp only [vmStep0, VM.stepSafeAux, loadWidthBA]
    rw [ld8_off_congr ha' _ (memWidth_w8_fit rfl hfit)]

private theorem bit_ld4_elim {fe ss : Nat} {sIdx d a : Slot} {mask : UInt64}
    {st st' : BitSymState} (h : stepBitSym fe ss sIdx st (.ld4 d a mask) = some st') :
    st.stored = false ∧ mask = 0xffffffff ∧ ∃ addr,
      resolveBitPtr? .w4 (st.slots.getD a.toNat .unk) = some (sIdx, addr) ∧
      ({ st with elemLoads := (.w4, addr) :: st.elemLoads }).setSlot d (.loaded .w4 addr) =
        some st' := by
  change (if !st.stored && !st.scanned && mask == 0xffffffff then
      match resolveBitPtr? .w4 (st.slots.getD a.toNat .unk) with
      | some (idx, addr) =>
        if idx == sIdx then
          ({ st with elemLoads := (.w4, addr) :: st.elemLoads }).setSlot d (.loaded .w4 addr)
        else none
      | none => none
    else none) = some st' at h
  obtain ⟨hc, h⟩ := bit_ite_opt h
  refine bit_ba3 hc fun hstN _ hm => ?_
  cases hr : resolveBitPtr? .w4 (st.slots.getD a.toNat .unk) with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨idx, addr⟩; rw [hr] at h; dsimp only at h
    obtain ⟨hiq, hs⟩ := bit_ite_opt h; cases beq_iff_eq.mp hiq
    exact ⟨bit_not_eq_false hstN, beq_iff_eq.mp hm, addr, rfl, hs⟩

private theorem bit_ld8_elim {fe ss : Nat} {sIdx d a : Slot} {mask : UInt64}
    {st st' : BitSymState} (h : stepBitSym fe ss sIdx st (.ld8 d a mask) = some st') :
    st.stored = false ∧ mask = 0xffffffffffffffff ∧
    ((∃ addr, resolveBitPtr? .w8 (st.slots.getD a.toNat .unk) = some (sIdx, addr) ∧
        ({ st with elemLoads := (.w8, addr) :: st.elemLoads }).setSlot d (.loaded .w8 addr) =
          some st') ∨
     (∃ sPtr, st.slots.getD a.toNat .unk = .inv (.slot sPtr) ∧
        ({ st with invLoads := (sPtr, 0) :: st.invLoads }).setSlot d (.inv (.load8 sPtr 0)) =
          some st')) := by
  change (if !st.stored && !st.scanned && mask == 0xffffffffffffffff then
      match resolveBitPtr? .w8 (st.slots.getD a.toNat .unk) with
      | some (idx, addr) =>
        if idx == sIdx then
          ({ st with elemLoads := (.w8, addr) :: st.elemLoads }).setSlot d (.loaded .w8 addr)
        else none
      | none =>
        match st.slots.getD a.toNat .unk with
        | .inv (.slot sPtr) =>
          if sPtr != sIdx then
            ({ st with invLoads := (sPtr, 0) :: st.invLoads }).setSlot d (.inv (.load8 sPtr 0))
          else none
        | _ => none
    else none) = some st' at h
  obtain ⟨hc, h⟩ := bit_ite_opt h
  refine bit_ba3 hc fun hstN _ hm => ⟨bit_not_eq_false hstN, beq_iff_eq.mp hm, ?_⟩
  cases hr : resolveBitPtr? .w8 (st.slots.getD a.toNat .unk) with
  | some p =>
    rcases p with ⟨idx, addr⟩; rw [hr] at h; dsimp only at h
    obtain ⟨hiq, hs⟩ := bit_ite_opt h; cases beq_iff_eq.mp hiq
    exact Or.inl ⟨addr, rfl, hs⟩
  | none =>
    rw [hr] at h; dsimp only at h
    cases hv : st.slots.getD a.toNat .unk with
    | inv e =>
      rw [hv] at h
      cases e with
      | slot sPtr => dsimp only at h; obtain ⟨_, hs⟩ := bit_ite_opt h; exact Or.inr ⟨sPtr, rfl, hs⟩
      | _ => dsimp only at h; cases h
    | _ => rw [hv] at h; cases h

private theorem exec_bit_ld_ptr_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st ins = some st')
    (hinvLdOk : ∀ sP disp, (sP, disp) ∈ st'.invLoads →
      (evalInvD hi0 mem0 hmem0 (.load8 sP disp)).isSome = true)
    (helemLdOk : ∀ wL srcL a, (wL, srcL) ∈ st'.elemLoads →
      evalBitAddrD wL srcL hi0 mem0 hmem0 (getSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + wL.bytes ≤ mem0.size)
    (hld : (∃ d a m, ins = .ld4 d a m) ∨ (∃ d a m, ins = .ld8 d a m)) :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  have doElemPtr : ∀ {w d a} {mask : UInt64} {addr} (hw : w = .w4 ∨ w = .w8),
      mask = w.loadMask → ins = mkLdPtrInstr w d a mask →
      st.stored = false → resolveBitPtr? w (st.slots.getD a.toNat .unk) = some (sIdx, addr) →
      ({ st with elemLoads := (w, addr) :: st.elemLoads }).setSlot d (.loaded w addr) = some st' →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc :=
    fun {w d a mask addr} hw hmask hinsEq hstF hr hs => by
    have haLt : a.toNat < ns :=
      hinv.slotsSz ▸ bitSymVal_lt_ns (fun hu => by rw [hu] at hr; cases hr)
    have hsemA := resolveBitPtr?_sem hr (hinv.sem a haLt)
    have hsp := bitSetSlot_props (st := { st with elemLoads := (w, addr) :: st.elemLoads }) hszSt hs
    have hfit0 : (getSlotD hi a).toUSize.toNat + w.bytes ≤ mem0.size :=
      helemLdOk w addr (getSlotD hi a)
        (by rw [hsp.2.2.2.2.2.2.1]; exact List.mem_cons_self) hsemA.2.2
    have hmEq : mem = mem0 := hinv.memInv.1 hstF
    obtain ⟨hins', haux'⟩ := exec_bit_mkLdPtr (hmem := hmem) (hhi := hhi) (pc := pc)
      (aVal := getSlotD hi a) hw hinsEq rfl (hmEq ▸ hfit0) (slotOk_of_lt hnsHi hsp.1)
      (slotOk_of_lt hnsHi haLt)
    have hvEq : loadWidthBA w mem (getSlotD hi a).toUSize (hmEq ▸ hfit0) hmem &&& mask =
        loadWidthBA w mem0 (getSlotD hi a).toUSize hfit0 hmem0 := by
      subst hmEq hmask; exact loadWidthBA_mask hfit0 hmem0
    have hcr : isCallOrRet ins = false := by subst hinsEq; rcases hw with rfl | rfl <;> rfl
    exact bitSymInv_reg_step hns hhi0 hpc hcode hcr hinv hs
      ⟨getSlotD hi a, hsemA.2.2, hfit0, hvEq⟩ hins' (fun _ _ _ => haux')
  rcases hld with ⟨d, a, mask, rfl⟩ | ⟨d, a, mask, rfl⟩
  · obtain ⟨hstF, rfl, addr, hr, hs⟩ := bit_ld4_elim hstep
    exact doElemPtr (Or.inl rfl) rfl rfl hstF hr hs
  · obtain ⟨hstF, rfl, hcases⟩ := bit_ld8_elim hstep
    rcases hcases with ⟨addr, hr, hs⟩ | ⟨sPtr, hv, hs⟩
    · exact doElemPtr (Or.inr rfl) rfl rfl hstF hr hs
    · have hmEq : mem = mem0 := hinv.memInv.1 hstF
      have haLt := bit_slot_lt hinv hv (by intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      have hvA := invSlot_val hA
      have hsp := bitSetSlot_props (st := { st with invLoads := (sPtr, 0) :: st.invLoads }) hszSt hs
      have hisSome := hinvLdOk sPtr 0 (by rw [hsp.2.2.2.2.2.2.2.1]; exact List.mem_cons_self)
      cases hEv : evalInvD hi0 mem0 hmem0 (.load8 sPtr 0) with
      | none => rw [hEv] at hisSome; cases hisSome
      | some vLd =>
        obtain ⟨bV, hbG, hfitL, hvLdEq⟩ := evalInvExpr_load8_fit hEv
        cases (Option.some.inj hbG).symm
        have hadd0 : getSlotD hi0 sPtr + 0 = getSlotD hi0 sPtr := UInt64.add_zero _
        have hfit0 : (getSlotD hi a).toUSize.toNat + MemWidth.w8.bytes ≤ mem0.size := by
          rw [hvA]; rw [hadd0] at hfitL; exact Nat.succ_le_of_lt hfitL
        obtain ⟨hins', haux'⟩ := exec_bit_mkLdPtr (hmem := hmem) (hhi := hhi) (pc := pc)
          (w := .w8) (aVal := getSlotD hi a) (Or.inr rfl) rfl rfl (hmEq ▸ hfit0)
          (slotOk_of_lt hnsHi hsp.1) (slotOk_of_lt hnsHi haLt)
        have hvEq : loadWidthBA .w8 mem (getSlotD hi a).toUSize (hmEq ▸ hfit0) hmem &&&
            0xffffffffffffffff = vLd := by
          subst hmEq; rw [u64_and_all1, hvLdEq]; unfold loadWidthBA
          exact ld8_off_congr (congrArg UInt64.toUSize (hvA.trans hadd0.symm)) _ hfitL
        exact bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hs
          ⟨hA.1, by rw [hvEq]; exact hEv⟩ hins' (fun _ _ _ => haux')

private theorem bit_ld4x_elim {fe ss : Nat} {sIdx d b i : Slot} {disp mask : UInt64}
    {st st' : BitSymState} (h : stepBitSym fe ss sIdx st (.ld4x d b i disp mask) = some st') :
    st.stored = false ∧ mask = 0xffffffff ∧ ∃ addr,
      resolveBitIndexed4? st b i disp = some (sIdx, addr) ∧
      ({ st with elemLoads := (.w4, addr) :: st.elemLoads }).setSlot d (.loaded .w4 addr) =
        some st' := by
  change (if !st.stored && !st.scanned && mask == 0xffffffff then
      match resolveBitIndexed4? st b i disp with
      | some (idx, addr) =>
        if idx == sIdx then
          ({ st with elemLoads := (.w4, addr) :: st.elemLoads }).setSlot d (.loaded .w4 addr)
        else none
      | none => none
    else none) = some st' at h
  obtain ⟨hc, h⟩ := bit_ite_opt h
  refine bit_ba3 hc fun hstN _ hm => ?_
  cases hr : resolveBitIndexed4? st b i disp with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨idx, addr⟩; rw [hr] at h; dsimp only at h
    obtain ⟨hiq, hs⟩ := bit_ite_opt h; cases beq_iff_eq.mp hiq
    exact ⟨bit_not_eq_false hstN, beq_iff_eq.mp hm, addr, rfl, hs⟩

private theorem bit_ld8d_elim {fe ss : Nat} {sIdx d b : Slot} {disp mask : UInt64}
    {st st' : BitSymState} (h : stepBitSym fe ss sIdx st (.ld8d d b disp mask) = some st') :
    st.stored = false ∧ mask = 0xffffffffffffffff ∧
    ((∃ addr, resolveBitPtr? .w8 (st.slots.getD b.toNat .unk) = some (sIdx, addr) ∧
        let addr' := { addr with disp := addr.disp + disp }
        ({ st with elemLoads := (.w8, addr') :: st.elemLoads }).setSlot d (.loaded .w8 addr') =
          some st') ∨
     (∃ sPtr, st.slots.getD b.toNat .unk = .inv (.slot sPtr) ∧
        ({ st with invLoads := (sPtr, disp) :: st.invLoads }).setSlot d (.inv (.load8 sPtr disp)) =
          some st')) := by
  change (if !st.stored && !st.scanned && mask == 0xffffffffffffffff then
      match resolveBitPtr? .w8 (st.slots.getD b.toNat .unk) with
      | some (idx, addr) =>
        if idx == sIdx then
          let addr' := { addr with disp := addr.disp + disp }
          ({ st with elemLoads := (.w8, addr') :: st.elemLoads }).setSlot d (.loaded .w8 addr')
        else none
      | none =>
        match st.slots.getD b.toNat .unk with
        | .inv (.slot sPtr) =>
          if sPtr != sIdx then
            ({ st with invLoads := (sPtr, disp) :: st.invLoads }).setSlot d
              (.inv (.load8 sPtr disp))
          else none
        | _ => none
    else none) = some st' at h
  obtain ⟨hc, h⟩ := bit_ite_opt h
  refine bit_ba3 hc fun hstN _ hm => ⟨bit_not_eq_false hstN, beq_iff_eq.mp hm, ?_⟩
  cases hr : resolveBitPtr? .w8 (st.slots.getD b.toNat .unk) with
  | some p =>
    rcases p with ⟨idx, addr⟩; rw [hr] at h; dsimp only at h
    obtain ⟨hiq, hs⟩ := bit_ite_opt h; cases beq_iff_eq.mp hiq
    exact Or.inl ⟨addr, rfl, hs⟩
  | none =>
    rw [hr] at h; dsimp only at h
    cases hv : st.slots.getD b.toNat .unk with
    | inv e =>
      rw [hv] at h
      cases e with
      | slot sPtr => dsimp only at h; obtain ⟨_, hs⟩ := bit_ite_opt h; exact Or.inr ⟨sPtr, rfl, hs⟩
      | _ => dsimp only at h; cases h
    | _ => rw [hv] at h; cases h

private theorem exec_bit_ld_idx_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st ins = some st')
    (hinvLdOk : ∀ sP disp, (sP, disp) ∈ st'.invLoads →
      (evalInvD hi0 mem0 hmem0 (.load8 sP disp)).isSome = true)
    (helemLdOk : ∀ wL srcL a, (wL, srcL) ∈ st'.elemLoads →
      evalBitAddrD wL srcL hi0 mem0 hmem0 (getSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + wL.bytes ≤ mem0.size)
    (hld : (∃ d b i disp m, ins = .ld4x d b i disp m) ∨
           (∃ d b disp m, ins = .ld8d d b disp m)) :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  rcases hld with ⟨d, b, i, disp, mask, rfl⟩ | ⟨d, b, disp, mask, rfl⟩
  · obtain ⟨hstF, rfl, addr, hr, hs⟩ := bit_ld4x_elim hstep
    have hmEq : mem = mem0 := hinv.memInv.1 hstF
    obtain ⟨hbLt, hiLt, _, _, hAE⟩ := resolveBitIndexed4?_sem hinv hr
    have hsp := bitSetSlot_props (st := { st with elemLoads := (.w4, addr) :: st.elemLoads })
      hszSt hs
    let aVal := getSlotD hi b + (getSlotD hi i <<< 2) + disp
    have hfit0 : aVal.toUSize.toNat + MemWidth.w4.bytes ≤ mem0.size :=
      helemLdOk .w4 addr aVal (by rw [hsp.2.2.2.2.2.2.1]; exact List.mem_cons_self) hAE
    have hb := slotOk_of_lt hnsHi hbLt; have hi' := slotOk_of_lt hnsHi hiLt
    have haEq : (Frame.get hi b hb hhi + (Frame.get hi i hi' hhi <<< 2) + disp).toUSize =
        aVal.toUSize :=
      congrArg UInt64.toUSize (by rw [← getSlotD_eq hb hhi, ← getSlotD_eq hi' hhi])
    refine bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hs ⟨aVal, hAE, hfit0, rfl⟩
      ⟨slotOk_of_lt hnsHi hsp.1, hb, hi', fun _ _ _ => memWidth_w4_fit haEq (hmEq ▸ hfit0)⟩
      (fun _ _ _ => ?_)
    dsimp only [vmStep0, VM.stepSafeAux, loadWidthBA]; subst hmEq
    rw [ld4_off_congr haEq _ (memWidth_w4_fit rfl hfit0)]
    have hm := loadWidthBA_mask hfit0 hmem0
    dsimp only [loadWidthBA, MemWidth.loadMask] at hm; rw [hm]
  · obtain ⟨hstF, rfl, hcases⟩ := bit_ld8d_elim hstep
    have hmEq : mem = mem0 := hinv.memInv.1 hstF
    rcases hcases with ⟨addr, hr, hs⟩ | ⟨sPtr, hv, hs⟩
    · have hbLt : b.toNat < ns :=
        hinv.slotsSz ▸ bitSymVal_lt_ns (fun hu => by rw [hu] at hr; cases hr)
      have hsemB := resolveBitPtr?_sem hr (hinv.sem b hbLt)
      let addr' := { addr with disp := addr.disp + disp }
      have hAE' : evalBitAddrD .w8 addr' hi0 mem0 hmem0 (getSlotD hi0 sIdx) =
          some (getSlotD hi b + disp) := evalBitAddrD_add_disp hsemB.2.2
      have hsp := bitSetSlot_props (st := { st with elemLoads := (.w8, addr') :: st.elemLoads })
        hszSt hs
      let aVal := getSlotD hi b + disp
      have hfit0 : aVal.toUSize.toNat + MemWidth.w8.bytes ≤ mem0.size :=
        helemLdOk .w8 addr' aVal (by rw [hsp.2.2.2.2.2.2.1]; exact List.mem_cons_self) hAE'
      have hb := slotOk_of_lt hnsHi hbLt
      have haEq : (Frame.get hi b hb hhi + disp).toUSize = aVal.toUSize :=
        congrArg UInt64.toUSize (by rw [← getSlotD_eq hb hhi])
      refine bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hs ⟨aVal, hAE', hfit0, rfl⟩
        ⟨slotOk_of_lt hnsHi hsp.1, hb, fun _ _ => memWidth_w8_fit haEq (hmEq ▸ hfit0)⟩
        (fun _ _ _ => ?_)
      dsimp only [vmStep0, VM.stepSafeAux, loadWidthBA]; subst hmEq
      rw [ld8_off_congr haEq _ (memWidth_w8_fit rfl hfit0), u64_and_all1]
    · have hbLt := bit_slot_lt hinv hv (by intro h; cases h)
      have hB := hinv.sem b hbLt; rw [hv] at hB
      have hvB := invSlot_val hB
      have hsp := bitSetSlot_props (st := { st with invLoads := (sPtr, disp) :: st.invLoads })
        hszSt hs
      have hisSome := hinvLdOk sPtr disp (by rw [hsp.2.2.2.2.2.2.2.1]; exact List.mem_cons_self)
      cases hEv : evalInvD hi0 mem0 hmem0 (.load8 sPtr disp) with
      | none => rw [hEv] at hisSome; cases hisSome
      | some vLd =>
        obtain ⟨bV, hbG, hfitL, hvLdEq⟩ := evalInvExpr_load8_fit hEv
        cases (Option.some.inj hbG).symm
        have hb := slotOk_of_lt hnsHi hbLt
        have haEq : (Frame.get hi b hb hhi + disp).toUSize = (getSlotD hi0 sPtr + disp).toUSize :=
          congrArg UInt64.toUSize (by rw [← getSlotD_eq hb hhi, hvB])
        refine bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hs ⟨hB.1, hEv⟩
          ⟨slotOk_of_lt hnsHi hsp.1, hb, fun _ _ => by rw [haEq, hmEq]; exact hfitL⟩
          (fun _ _ _ => ?_)
        dsimp only [vmStep0, VM.stepSafeAux]; subst hmEq
        rw [ld8_off_congr haEq _ hfitL, u64_and_all1, ← hvLdEq]

private theorem exec_bit_doStore {P : Prog} {ns : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {ins : Instr}
    {w : MemWidth} {dstIdx : Slot} {dstAddr : BitAddrSpec} {vSlot : Slot} {aVal : UInt64}
    (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hdstOk : ∀ w dst op a, st.stored = false → st'.stored = true →
      st'.width? = some w → st'.dstAddr? = some dst → st'.op? = some op →
      evalBitAddrD w dst hi0 mem0 hmem0 (getSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + w.bytes ≤ mem0.size)
    (haEv : evalBitAddrD w dstAddr hi0 mem0 hmem0 (getSlotD hi0 dstIdx) = some aVal)
    (hst : stepBitStore sIdx st w dstIdx dstAddr vSlot = some st')
    (hcr : isCallOrRet ins = false)
    (hvm : ∀ (_ : vSlot.toNat < ns) (hfit : aVal.toUSize.toNat + w.bytes ≤ mem.size)
       (hmem' : mem.size < USize.size) (hhi' : hi.size < USize.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem' hhi' ins hins =
          .next (pc + 1) hi (storeWidthBA w mem aVal.toUSize (getSlotD hi vSlot) hfit hmem')
            ⟨[], [], 0, 0⟩) :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  obtain ⟨hstF, hscF, hdi, op, hst'Eq, hcases⟩ := stepBitStore_elim hst
  subst dstIdx
  have hmEq : mem = mem0 := hinv.memInv.1 hstF
  have hvVal : vSlot.toNat < ns ∧
      evalBitOpResD w op sIdx hi0 mem0 hmem0 = some (getSlotD hi vSlot) := by
    rcases hcases with ⟨src, rfl, hv⟩ | ⟨bop, src, mask, rfl, hv⟩ | ⟨bop, srcA, srcB, rfl, hv⟩
    · have hvLt := bit_slot_lt hinv hv (by intro h; cases h)
      have hS := hinv.sem vSlot hvLt; rw [hv] at hS; obtain ⟨aS, hAE, hfitS, hvS⟩ := hS
      exact ⟨hvLt, by
        unfold evalBitOpResD; dsimp only; rw [hAE]; dsimp only; rw [dite_eq_left hfitS, hvS]⟩
    · have hvLt := bit_slot_lt hinv hv (by intro h; cases h)
      have hS := hinv.sem vSlot hvLt; rw [hv] at hS; obtain ⟨aS, mVal, hAE, hmE, hfitS, hvS⟩ := hS
      exact ⟨hvLt, by
        unfold evalBitOpResD; dsimp only; rw [hAE, hmE]; dsimp only; rw [dite_eq_left hfitS, hvS]⟩
    · have hvLt := bit_slot_lt hinv hv (by intro h; cases h)
      have hS := hinv.sem vSlot hvLt; rw [hv] at hS
      obtain ⟨aA, aB, hAE, hBE, hfitA, hfitB, hvS⟩ := hS
      exact ⟨hvLt, by
        unfold evalBitOpResD; dsimp only; rw [hAE, hBE]; dsimp only
        rw [dite_eq_left hfitA, dite_eq_left hfitB, hvS]⟩
  have hfit0 : aVal.toUSize.toNat + w.bytes ≤ mem0.size :=
    hdstOk w dstAddr op aVal hstF (by rw [hst'Eq]) (by rw [hst'Eq]) (by rw [hst'Eq])
      (by rw [hst'Eq]) haEv
  obtain ⟨hins', hstep'⟩ := hvm hvVal.1 (hmEq ▸ hfit0) hmem hhi
  subst hst'Eq
  have hmemEq' : storeWidthBA w mem aVal.toUSize (getSlotD hi vSlot) (hmEq ▸ hfit0) hmem =
      storeWidthBA w mem0 aVal.toUSize (getSlotD hi vSlot) hfit0 hmem0 := by subst hmEq; rfl
  refine ⟨hi, _, .one hpc hmem hhi hcode hcr hins' hstep',
    hinv.slotsSz, hinv.wrSz, hinv.wrPreSz, hinv.hiSz,
    (storeWidthBA_size ..).trans hinv.memSz, hinv.unwr, hinv.unwrPre, hinv.sem,
    ⟨(fun hf => by cases hf),
     fun _ => ⟨hscF, w, dstAddr, op, aVal, getSlotD hi vSlot, rfl, rfl, rfl, haEv, hvVal.2,
       hfit0, hmemEq'⟩⟩,
    fun ht => by rw [hscF] at ht; cases ht⟩

private theorem exec_bit_st_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st ins = some st')
    (hdstOk : ∀ w dst op a, st.stored = false → st'.stored = true →
      st'.width? = some w → st'.dstAddr? = some dst → st'.op? = some op →
      evalBitAddrD w dst hi0 mem0 hmem0 (getSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + w.bytes ≤ mem0.size)
    (hst : (∃ v a, ins = .st4 v a) ∨ (∃ v a, ins = .st8 v a) ∨
           (∃ v b i disp, ins = .st4x v b i disp) ∨ (∃ v b disp, ins = .st8d v b disp)) :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have doPtrSt : ∀ {w v a} (hw : w = .w4 ∨ w = .w8),
      ins = (match w with | .w4 => .st4 v a | _ => .st8 v a) →
      (match resolveBitPtr? w (st.slots.getD a.toNat .unk) with
       | some (idx, addr) => stepBitStore sIdx st w idx addr v
       | none => none) = some st' →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun {w v a} hw hinsEq hs => by
    cases hr : resolveBitPtr? w (st.slots.getD a.toNat .unk) with
    | none => rw [hr] at hs; cases hs
    | some p =>
      rcases p with ⟨idx, addr⟩; rw [hr] at hs
      have haLt : a.toNat < ns :=
        hinv.slotsSz ▸ bitSymVal_lt_ns (fun hu => by rw [hu] at hr; cases hr)
      have hsemA := resolveBitPtr?_sem hr (hinv.sem a haLt)
      have ha := slotOk_of_lt hnsHi haLt
      have hcr : isCallOrRet ins = false := by subst hinsEq; rcases hw with rfl | rfl <;> rfl
      refine exec_bit_doStore hhi0 hpc hcode hinv hdstOk hsemA.2.2 hs hcr
        (fun hvLt hfit hmem' hhi' => ?_)
      have hv := slotOk_of_lt hnsHi hvLt
      have ha' : (Frame.get hi a ha hhi').toUSize = (getSlotD hi a).toUSize :=
        congrArg UInt64.toUSize (getSlotD_eq ha hhi').symm
      rcases hw with rfl | rfl <;> subst hinsEq
      · refine ⟨⟨hv, ha, fun _ _ => memWidth_w4_fit ha' hfit⟩, ?_⟩
        dsimp only [vmStep0, VM.stepSafeAux, storeWidthBA]
        rw [dite_eq_right Bool.false_ne_true, ← getSlotD_eq hv hhi',
          st4_off_congr ha' _ (memWidth_w4_fit rfl hfit)]
      · refine ⟨⟨hv, ha, fun _ _ => memWidth_w8_fit ha' hfit⟩, ?_⟩
        dsimp only [vmStep0, VM.stepSafeAux, storeWidthBA]
        rw [dite_eq_right Bool.false_ne_true, ← getSlotD_eq hv hhi',
          st8_off_congr ha' _ (memWidth_w8_fit rfl hfit)]
  rcases hst with ⟨v, a, rfl⟩ | ⟨v, a, rfl⟩ | ⟨v, b, i, disp, rfl⟩ | ⟨v, b, disp, rfl⟩
  · exact doPtrSt (Or.inl rfl) rfl hstep
  · exact doPtrSt (Or.inr rfl) rfl hstep
  · change (match resolveBitIndexed4? st b i disp with
      | some (idx, addr) => stepBitStore sIdx st .w4 idx addr v | none => none) = some st' at hstep
    cases hr : resolveBitIndexed4? st b i disp with
    | none => rw [hr] at hstep; cases hstep
    | some p =>
      rcases p with ⟨idx, addr⟩; rw [hr] at hstep
      obtain ⟨hbLt, hiLt, _, _, hAE⟩ := resolveBitIndexed4?_sem hinv hr
      have hb := slotOk_of_lt hnsHi hbLt; have hi' := slotOk_of_lt hnsHi hiLt
      exact exec_bit_doStore hhi0 hpc hcode hinv hdstOk hAE hstep rfl
        (fun hvLt hfit hmem' hhi' => by
          have hv := slotOk_of_lt hnsHi hvLt
          have ha' : (Frame.get hi b hb hhi' + (Frame.get hi i hi' hhi' <<< 2) + disp).toUSize =
              (getSlotD hi b + (getSlotD hi i <<< 2) + disp).toUSize :=
            congrArg UInt64.toUSize (by rw [← getSlotD_eq hb hhi', ← getSlotD_eq hi' hhi'])
          refine ⟨⟨hv, hb, hi', fun _ _ _ => memWidth_w4_fit ha' hfit⟩, ?_⟩
          dsimp only [vmStep0, VM.stepSafeAux, storeWidthBA]
          rw [dite_eq_right Bool.false_ne_true, ← getSlotD_eq hv hhi',
            st4_off_congr ha' _ (memWidth_w4_fit rfl hfit)])
  · change (match resolveBitPtr? .w8 (st.slots.getD b.toNat .unk) with
      | some (idx, addr) => stepBitStore sIdx st .w8 idx { addr with disp := addr.disp + disp } v
      | none => none) = some st' at hstep
    cases hr : resolveBitPtr? .w8 (st.slots.getD b.toNat .unk) with
    | none => rw [hr] at hstep; cases hstep
    | some p =>
      rcases p with ⟨idx, addr⟩; rw [hr] at hstep
      have hbLt : b.toNat < ns :=
        hinv.slotsSz ▸ bitSymVal_lt_ns (fun hu => by rw [hu] at hr; cases hr)
      have hsemB := resolveBitPtr?_sem hr (hinv.sem b hbLt)
      let addr' := { addr with disp := addr.disp + disp }
      have hAE' : evalBitAddrD .w8 addr' hi0 mem0 hmem0 (getSlotD hi0 idx) =
          some (getSlotD hi b + disp) := evalBitAddrD_add_disp hsemB.2.2
      have hb := slotOk_of_lt hnsHi hbLt
      exact exec_bit_doStore hhi0 hpc hcode hinv hdstOk hAE' hstep rfl
        (fun hvLt hfit hmem' hhi' => by
          have hv := slotOk_of_lt hnsHi hvLt
          have ha' : (Frame.get hi b hb hhi' + disp).toUSize = (getSlotD hi b + disp).toUSize :=
            congrArg UInt64.toUSize (by rw [← getSlotD_eq hb hhi'])
          refine ⟨⟨hv, hb, fun _ _ => memWidth_w8_fit ha' hfit⟩, ?_⟩
          dsimp only [vmStep0, VM.stepSafeAux, storeWidthBA]
          rw [dite_eq_right Bool.false_ne_true, ← getSlotD_eq hv hhi',
            st8_off_congr ha' _ (memWidth_w8_fit rfl hfit)])

/-! ## 3. Early-Exit Scan Branch Step Lemmas & Unified `stepBitSym_exec` -/

private abbrev BitScanStepOut (P : Prog) (fn : FnInfo) (ns : Nat) (sIdx : Slot)
    (hi0 hi mem0 mem : ByteArray) (hmem0 : mem0.size < USize.size)
    (st' : BitSymState) (pc : USize) : Prop :=
  (∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
    BitSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem') ∨
  (st'.scanned = true ∧ st'.stored = false ∧
    ∃ w' pred' arr' arg' fOff a' v' argV' pcF,
      st'.width? = some w' ∧ st'.op? = some (.bitScan pred' arr' arg' fOff) ∧
      evalBitAddrD w' arr' hi0 mem0 hmem0 (getSlotD hi0 sIdx) = some a' ∧
      evalInvD hi0 mem0 hmem0 arg' = some argV' ∧
      (∃ hfit : a'.toUSize.toNat + w'.bytes ≤ mem0.size,
        v' = loadWidthBA w' mem0 a'.toUSize hfit hmem0) ∧
      evalBitScanPred pred' v' argV' = true ∧
      pcF.toNat = fn.entry.toNat + fOff ∧
      LocalSteps P pc hi mem pcF hi mem0 ∧
      ∀ s : Slot, s.toNat < ns → st'.writtenPreScan.getD s.toNat false = false →
        getSlotD hi s = getSlotD hi0 s)

private theorem exec_bit_doScan {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns : Nat} {sIdx : Slot} {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {ins : Instr}
    {w : MemWidth} {pred : BitScanPred} {arr : BitAddrSpec} {arg : InvExpr}
    {tgtPc : UInt32} {aVal vVal argVal : UInt64}
    (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (haEv : evalBitAddrD w arr hi0 mem0 hmem0 (getSlotD hi0 sIdx) = some aVal)
    (hargEv : evalInvD hi0 mem0 hmem0 arg = some argVal)
    (hvLd : ∃ hfit : aVal.toUSize.toNat + w.bytes ≤ mem0.size,
      vVal = loadWidthBA w mem0 aVal.toUSize hfit hmem0)
    (hsc : stepBitScanBranch fn.entry.toNat slice.size st w pred arr arg tgtPc = some st')
    (hcr : isCallOrRet ins = false)
    (hvm : ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
      vmStep0 P pc hi mem (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0) ins hins =
        .next (if evalBitScanPred pred vVal argVal then tgtPc.toUSize else pc + 1)
          hi mem ⟨[], [], 0, 0⟩) :
    BitScanStepOut P fn ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  obtain ⟨hstF, hscF, hle, hst'Eq⟩ := stepBitScanBranch_elim hsc
  subst hst'Eq
  have hmEq : mem = mem0 := hinv.memInv.1 hstF
  obtain ⟨hins', hstep'⟩ := hvm
  cases hpr : evalBitScanPred pred vVal argVal with
  | true =>
    right; rw [hpr, ite_eq_left rfl] at hstep'
    refine ⟨rfl, hstF, w, pred, arr, arg, tgtPc.toNat - fn.entry.toNat, aVal, vVal, argVal,
      tgtPc.toUSize, rfl, rfl, haEv, hargEv, hvLd, hpr,
      (UInt32.toNat_toUSize tgtPc).trans (Nat.add_sub_of_le hle).symm,
      by subst hmEq; exact .one hpc hmem hhi hcode hcr hins' hstep',
      hinv.unwrPre hscF⟩
  | false =>
    left; rw [hpr, ite_eq_right Bool.false_ne_true] at hstep'
    refine ⟨hi, mem, .one hpc hmem hhi hcode hcr hins' hstep',
      hinv.slotsSz, hinv.wrSz, hinv.wrPreSz, hinv.hiSz, hinv.memSz,
      hinv.unwr, (fun h => by cases h), hinv.sem,
      ⟨(fun _ => hmEq), fun h => by rw [hstF] at h; cases h⟩,
      fun _ => ⟨hstF, hmEq, w, pred, arr, arg, tgtPc.toNat - fn.entry.toNat,
        aVal, vVal, argVal, rfl, rfl, rfl, haEv, hargEv, hvLd, hpr⟩⟩

private theorem bit_scan_imm0_elim {fe ss : Nat} {st st' : BitSymState} {a : Slot} {tgtPc : UInt32}
    {pAnd pLd : BitScanPred}
    (h : (match st.slots.getD a.toNat .unk with
      | .bitUnaryVal w .and arr mask => stepBitScanBranch fe ss st w pAnd arr mask tgtPc
      | .loaded w arr => stepBitScanBranch fe ss st w pLd arr (.const 0) tgtPc
      | _ => none) = some st') :
    (∃ w arr mask, st.slots.getD a.toNat .unk = .bitUnaryVal w .and arr mask ∧
      stepBitScanBranch fe ss st w pAnd arr mask tgtPc = some st') ∨
    (∃ w arr, st.slots.getD a.toNat .unk = .loaded w arr ∧
      stepBitScanBranch fe ss st w pLd arr (.const 0) tgtPc = some st') := by
  cases hv : st.slots.getD a.toNat .unk with
  | bitUnaryVal w bop arr mask =>
    rw [hv] at h
    cases bop with
    | and => dsimp only at h; exact Or.inl ⟨w, arr, mask, rfl, h⟩
    | _ => dsimp only at h; cases h
  | loaded w arr => rw [hv] at h; dsimp only at h; exact Or.inr ⟨w, arr, rfl, h⟩
  | _ => rw [hv] at h; cases h

private theorem bit_scan_imm_elim {fe ss : Nat} {st st' : BitSymState} {a : Slot} {imm : UInt64}
    {tgtPc : UInt32} {pLd : BitScanPred}
    (h : (match st.slots.getD a.toNat .unk with
      | .loaded w arr => stepBitScanBranch fe ss st w pLd arr (.const imm) tgtPc
      | _ => none) = some st') :
    ∃ w arr, st.slots.getD a.toNat .unk = .loaded w arr ∧
      stepBitScanBranch fe ss st w pLd arr (.const imm) tgtPc = some st' := by
  cases hv : st.slots.getD a.toNat .unk with
  | loaded w arr => rw [hv] at h; dsimp only at h; exact ⟨w, arr, rfl, h⟩
  | _ => rw [hv] at h; cases h

private theorem bit_scan_pair_elim {fe ss : Nat} {st st' : BitSymState} {a b : Slot}
    {tgtPc : UInt32} {p : BitScanPred}
    (h : (match st.slots.getD a.toNat .unk, st.slots.getD b.toNat .unk with
      | .loaded w arr, .inv arg | .inv arg, .loaded w arr =>
        stepBitScanBranch fe ss st w p arr arg tgtPc
      | _, _ => none) = some st') :
    (∃ w arr arg, st.slots.getD a.toNat .unk = .loaded w arr ∧
      st.slots.getD b.toNat .unk = .inv arg ∧
      stepBitScanBranch fe ss st w p arr arg tgtPc = some st') ∨
    (∃ w arr arg, st.slots.getD a.toNat .unk = .inv arg ∧
      st.slots.getD b.toNat .unk = .loaded w arr ∧
      stepBitScanBranch fe ss st w p arr arg tgtPc = some st') := by
  cases hva : st.slots.getD a.toNat .unk with
  | inv arg =>
    rw [hva] at h
    cases hvb : st.slots.getD b.toNat .unk with
    | loaded w arr => rw [hvb] at h; dsimp only at h; exact Or.inr ⟨w, arr, arg, rfl, rfl, h⟩
    | _ => rw [hvb] at h; cases h
  | loaded w arr =>
    rw [hva] at h
    cases hvb : st.slots.getD b.toNat .unk with
    | inv arg => rw [hvb] at h; dsimp only at h; exact Or.inl ⟨w, arr, arg, rfl, rfl, h⟩
    | _ => rw [hvb] at h; cases h
  | _ => rw [hva] at h; cases h

private theorem exec_bit_scan_step {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns : Nat} {sIdx : Slot} {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fn.entry.toNat slice.size sIdx st ins = some st')
    (hbr : (∃ a imm t, ins = .jneI a imm t) ∨ (∃ a imm t, ins = .jeqI a imm t) ∨
           (∃ a imm t, ins = .jtst a imm t) ∨ (∃ a imm t, ins = .jntst a imm t) ∨
           (∃ a b t, ins = .jeq a b t) ∨ (∃ a b t, ins = .jne a b t)) :
    BitScanStepOut P fn ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have doLoaded : ∀ {a w arr pred arg tgtPc},
      st.slots.getD a.toNat .unk = .loaded w arr →
      stepBitScanBranch fn.entry.toNat slice.size st w pred arr arg tgtPc = some st' →
      ∀ {argVal}, evalInvD hi0 mem0 hmem0 arg = some argVal → isCallOrRet ins = false →
      (∀ (aS : UInt64) (hfitA : aS.toUSize.toNat + w.bytes ≤ mem0.size) (ha : Frame.SlotOk hi a),
        getSlotD hi a = loadWidthBA w mem0 aS.toUSize hfitA hmem0 →
        ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
          vmStep0 P pc hi mem (hinv.memSz.symm ▸ hmem0) hhi ins hins =
            .next (if evalBitScanPred pred (loadWidthBA w mem0 aS.toUSize hfitA hmem0) argVal
              then tgtPc.toUSize else pc + 1) hi mem ⟨[], [], 0, 0⟩) →
      BitScanStepOut P fn ns sIdx hi0 hi mem0 mem hmem0 st' pc :=
    fun {a w arr pred arg tgtPc} hv hsc {argVal} hargE hcr hvm => by
      have haLt := bit_slot_lt hinv hv (by intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA; obtain ⟨aS, hAE, hfitA, hvA⟩ := hA
      exact exec_bit_doScan hhi0 hpc hcode hinv hAE hargE ⟨hfitA, rfl⟩ hsc hcr
        (hvm aS hfitA (slotOk_of_lt hnsHi haLt) hvA)
  have doAnd : ∀ {a w arr mask pred tgtPc},
      st.slots.getD a.toNat .unk = .bitUnaryVal w .and arr mask →
      stepBitScanBranch fn.entry.toNat slice.size st w pred arr mask tgtPc = some st' →
      isCallOrRet ins = false →
      (∀ (aS mV : UInt64) (hfitA : aS.toUSize.toNat + w.bytes ≤ mem0.size)
          (ha : Frame.SlotOk hi a),
        getSlotD hi a = evalBitOp .and (loadWidthBA w mem0 aS.toUSize hfitA hmem0) mV →
        ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
          vmStep0 P pc hi mem (hinv.memSz.symm ▸ hmem0) hhi ins hins =
            .next (if evalBitScanPred pred (loadWidthBA w mem0 aS.toUSize hfitA hmem0) mV
              then tgtPc.toUSize else pc + 1) hi mem ⟨[], [], 0, 0⟩) →
      BitScanStepOut P fn ns sIdx hi0 hi mem0 mem hmem0 st' pc :=
    fun {a w arr mask pred tgtPc} hv hsc hcr hvm => by
      have haLt := bit_slot_lt hinv hv (by intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA; obtain ⟨aS, mV, hAE, hmE, hfitA, hvA⟩ := hA
      exact exec_bit_doScan hhi0 hpc hcode hinv hAE hmE ⟨hfitA, rfl⟩ hsc hcr
        (hvm aS mV hfitA (slotOk_of_lt hnsHi haLt) hvA)
  have eqComm : ∀ x y : UInt64, (x == y) = (y == x) := fun x y => by
    by_cases h : x = y
    · subst h; rfl
    · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  have neComm : ∀ x y : UInt64, (x != y) = (y != x) := fun x y =>
    congrArg not (eqComm x y)
  rcases hbr with ⟨a, imm, tgtPc, rfl⟩ | ⟨a, imm, tgtPc, rfl⟩ | ⟨a, imm, tgtPc, rfl⟩ |
    ⟨a, imm, tgtPc, rfl⟩ | ⟨a, b, tgtPc, rfl⟩ | ⟨a, b, tgtPc, rfl⟩
  · rcases imm with ⟨⟨⟨v, hv⟩⟩⟩
    cases v with
    | zero =>
      rcases bit_scan_imm0_elim (pAnd := .andNz) (pLd := .neVal) hstep with
        ⟨w, arr, mask, hv, hsc⟩ | ⟨w, arr, hv, hsc⟩
      · exact doAnd hv hsc rfl fun _ _ _ ha hvA => ⟨ha, by
          dsimp only [vmStep0, VM.stepSafeAux, evalBitScanPred]
          rw [← getSlotD_eq ha hhi, hvA]; rfl⟩
      · exact doLoaded hv hsc rfl rfl fun _ _ ha hvA => ⟨ha, by
          dsimp only [vmStep0, VM.stepSafeAux, evalBitScanPred]
          rw [← getSlotD_eq ha hhi, hvA]; rfl⟩
    | succ v' =>
      obtain ⟨w, arr, hv, hsc⟩ :=
        bit_scan_imm_elim (imm := ⟨⟨⟨v' + 1, hv⟩⟩⟩) (pLd := .neVal) hstep
      exact doLoaded hv hsc rfl rfl fun _ _ ha hvA => ⟨ha, by
        dsimp only [vmStep0, VM.stepSafeAux, evalBitScanPred]
        rw [← getSlotD_eq ha hhi, hvA]; rfl⟩
  · rcases imm with ⟨⟨⟨v, hv⟩⟩⟩
    cases v with
    | zero =>
      rcases bit_scan_imm0_elim (pAnd := .andZero) (pLd := .eqVal) hstep with
        ⟨w, arr, mask, hv, hsc⟩ | ⟨w, arr, hv, hsc⟩
      · exact doAnd hv hsc rfl fun _ _ _ ha hvA => ⟨ha, by
          dsimp only [vmStep0, VM.stepSafeAux, evalBitScanPred]
          rw [← getSlotD_eq ha hhi, hvA]; rfl⟩
      · exact doLoaded hv hsc rfl rfl fun _ _ ha hvA => ⟨ha, by
          dsimp only [vmStep0, VM.stepSafeAux, evalBitScanPred]
          rw [← getSlotD_eq ha hhi, hvA]; rfl⟩
    | succ v' =>
      obtain ⟨w, arr, hv, hsc⟩ :=
        bit_scan_imm_elim (imm := ⟨⟨⟨v' + 1, hv⟩⟩⟩) (pLd := .eqVal) hstep
      exact doLoaded hv hsc rfl rfl fun _ _ ha hvA => ⟨ha, by
        dsimp only [vmStep0, VM.stepSafeAux, evalBitScanPred]
        rw [← getSlotD_eq ha hhi, hvA]; rfl⟩
  · obtain ⟨w, arr, hv, hsc⟩ := bit_scan_imm_elim (pLd := .andNz) hstep
    exact doLoaded hv hsc rfl rfl fun _ _ ha hvA => ⟨ha, by
      dsimp only [vmStep0, VM.stepSafeAux, evalBitScanPred]
      rw [← getSlotD_eq ha hhi, hvA]; rfl⟩
  · obtain ⟨w, arr, hv, hsc⟩ := bit_scan_imm_elim (pLd := .andZero) hstep
    exact doLoaded hv hsc rfl rfl fun _ _ ha hvA => ⟨ha, by
      dsimp only [vmStep0, VM.stepSafeAux, evalBitScanPred]
      rw [← getSlotD_eq ha hhi, hvA]; rfl⟩
  · rcases bit_scan_pair_elim (p := .eqVal) hstep with
      ⟨w, arr, arg, hva, hvb, hsc⟩ | ⟨w, arr, arg, hva, hvb, hsc⟩
    · have hbLt := bit_slot_lt hinv hvb (by intro h; cases h)
      have hB := hinv.sem b hbLt; rw [hvb] at hB
      exact doLoaded hva hsc hB.2 rfl fun _ _ ha hvA =>
        ⟨⟨ha, slotOk_of_lt hnsHi hbLt⟩, by
          dsimp only [vmStep0, VM.stepSafeAux, evalBitScanPred]
          rw [← getSlotD_eq ha hhi, ← getSlotD_eq (slotOk_of_lt hnsHi hbLt) hhi, hvA]; rfl⟩
    · have haLt := bit_slot_lt hinv hva (by intro h; cases h)
      have hA := hinv.sem a haLt; rw [hva] at hA
      exact doLoaded hvb hsc hA.2 rfl fun _ _ hb hvB =>
        ⟨⟨slotOk_of_lt hnsHi haLt, hb⟩, by
          dsimp only [vmStep0, VM.stepSafeAux, evalBitScanPred]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi, ← getSlotD_eq hb hhi, hvB, eqComm]; rfl⟩
  · rcases bit_scan_pair_elim (p := .neVal) hstep with
      ⟨w, arr, arg, hva, hvb, hsc⟩ | ⟨w, arr, arg, hva, hvb, hsc⟩
    · have hbLt := bit_slot_lt hinv hvb (by intro h; cases h)
      have hB := hinv.sem b hbLt; rw [hvb] at hB
      exact doLoaded hva hsc hB.2 rfl fun _ _ ha hvA =>
        ⟨⟨ha, slotOk_of_lt hnsHi hbLt⟩, by
          dsimp only [vmStep0, VM.stepSafeAux, evalBitScanPred]
          rw [← getSlotD_eq ha hhi, ← getSlotD_eq (slotOk_of_lt hnsHi hbLt) hhi, hvA]; rfl⟩
    · have haLt := bit_slot_lt hinv hva (by intro h; cases h)
      have hA := hinv.sem a haLt; rw [hva] at hA
      exact doLoaded hvb hsc hA.2 rfl fun _ _ hb hvB =>
        ⟨⟨slotOk_of_lt hnsHi haLt, hb⟩, by
          dsimp only [vmStep0, VM.stepSafeAux, evalBitScanPred]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi, ← getSlotD_eq hb hhi, hvB, neComm]; rfl⟩

public theorem stepBitSym_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns : Nat} {sIdx : Slot} {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fn.entry.toNat slice.size sIdx st ins = some st')
    (hinvLdOk : ∀ sP disp, (sP, disp) ∈ st'.invLoads →
      (evalInvD hi0 mem0 hmem0 (.load8 sP disp)).isSome = true)
    (helemLdOk : ∀ wL srcL a, (wL, srcL) ∈ st'.elemLoads →
      evalBitAddrD wL srcL hi0 mem0 hmem0 (getSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + wL.bytes ≤ mem0.size)
    (hdstOk : ∀ w dst op a, st.stored = false → st'.stored = true →
      st'.width? = some w → st'.dstAddr? = some dst → st'.op? = some op →
      evalBitAddrD w dst hi0 mem0 hmem0 (getSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + w.bytes ≤ mem0.size) :
    (∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      BitSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem') ∨
    (st'.scanned = true ∧ st'.stored = false ∧
      ∃ w pred arr arg fOff a v argVal pcF,
        st'.width? = some w ∧ st'.op? = some (.bitScan pred arr arg fOff) ∧
        evalBitAddrD w arr hi0 mem0 hmem0 (getSlotD hi0 sIdx) = some a ∧
        evalInvD hi0 mem0 hmem0 arg = some argVal ∧
        (∃ hfit : a.toUSize.toNat + w.bytes ≤ mem0.size,
          v = loadWidthBA w mem0 a.toUSize hfit hmem0) ∧
        evalBitScanPred pred v argVal = true ∧
        pcF.toNat = fn.entry.toNat + fOff ∧
        LocalSteps P pc hi mem pcF hi mem0 ∧
        ∀ s : Slot, s.toNat < ns → st'.writtenPreScan.getD s.toNat false = false →
          getSlotD hi s = getSlotD hi0 s) := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  have goMov : ∀ {d a}, isCallOrRet ins = false →
      (if a.toNat < st.slots.size then st.setSlot d (st.slots.getD a.toNat .unk) else none) =
        some st' →
      (∀ (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a),
        ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
          ∀ (hmem : mem.size < USize.size) (hhi' : hi.size < USize.size),
            vmStep0 P pc hi mem hmem hhi' ins hins =
              .next (pc + 1) (Frame.set hi d (getSlotD hi a) hd hhi') mem ⟨[], [], 0, 0⟩) →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun {d a} hcr hs hvm => by
    obtain ⟨haLt, hs⟩ := bit_ite_opt_p hs; rw [hinv.slotsSz] at haLt
    have ha := slotOk_of_lt hnsHi haLt
    have hd := slotOk_of_lt hnsHi (bitSetSlot_props hszSt hs).1
    obtain ⟨hins', haux'⟩ := hvm hd ha
    exact bitSymInv_reg_step hns hhi0 hpc hcode hcr hinv hs (hinv.sem a haLt) hins'
      (fun _ hmem hhi' => haux' hmem hhi')
  cases ins with
  | mov d a =>
    left; exact goMov rfl hstep fun hd ha => ⟨⟨hd, ha⟩, fun _ hhi' => by
      dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi']⟩
  | zext d a =>
    left; exact goMov rfl hstep fun hd ha => ⟨⟨hd, ha⟩, fun _ hhi' => by
      dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi']⟩
  | movI d imm =>
    left
    exact bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hstep ⟨trivial, rfl⟩
      (slotOk_of_lt hnsHi (bitSetSlot_props hszSt hstep).1) (fun _ _ _ => rfl)
  | trunc _ _ _ => left; exact exec_bit_trunc_step hns hhi0 hpc hcode hinv hstep
  | shlI _ _ _ _ => left; exact exec_bit_shlI_step hns hhi0 hpc hcode hinv hstep
  | mulI _ _ _ _ => left; exact exec_bit_mulI_step hns hhi0 hpc hcode hinv hstep
  | subI _ _ _ _ => left; exact exec_bit_subI_step hns hhi0 hpc hcode hinv hstep
  | addM _ _ _ _ => left; exact exec_bit_addM_step hns hhi0 hpc hcode hinv hstep
  | addI _ _ _ _ => left; exact exec_bit_addI_step hns hhi0 hpc hcode hinv hstep
  | and _ _ _ | or _ _ _ | xor _ _ _ =>
    left; exact exec_bit_binop_step hns hhi0 hpc hcode rfl hinv hstep
  | andI _ _ _ | orI _ _ _ | xorI _ _ _ =>
    left; exact exec_bit_immop_step hns hhi0 hpc hcode rfl hinv hstep
  | ld4 d a m =>
    left; exact exec_bit_ld_ptr_step hns hhi0 hpc hcode hinv hstep hinvLdOk helemLdOk
      (Or.inl ⟨d, a, m, rfl⟩)
  | ld8 d a m =>
    left; exact exec_bit_ld_ptr_step hns hhi0 hpc hcode hinv hstep hinvLdOk helemLdOk
      (Or.inr ⟨d, a, m, rfl⟩)
  | ld4x d b i disp m =>
    left; exact exec_bit_ld_idx_step hns hhi0 hpc hcode hinv hstep hinvLdOk helemLdOk
      (Or.inl ⟨d, b, i, disp, m, rfl⟩)
  | ld8d d b disp m =>
    left; exact exec_bit_ld_idx_step hns hhi0 hpc hcode hinv hstep hinvLdOk helemLdOk
      (Or.inr ⟨d, b, disp, m, rfl⟩)
  | st4 v a =>
    left; exact exec_bit_st_step hns hhi0 hpc hcode hinv hstep hdstOk (Or.inl ⟨v, a, rfl⟩)
  | st8 v a =>
    left; exact exec_bit_st_step hns hhi0 hpc hcode hinv hstep hdstOk (Or.inr (Or.inl ⟨v, a, rfl⟩))
  | st4x v b i disp =>
    left; exact exec_bit_st_step hns hhi0 hpc hcode hinv hstep hdstOk
      (Or.inr (Or.inr (Or.inl ⟨v, b, i, disp, rfl⟩)))
  | st8d v b disp =>
    left; exact exec_bit_st_step hns hhi0 hpc hcode hinv hstep hdstOk
      (Or.inr (Or.inr (Or.inr ⟨v, b, disp, rfl⟩)))
  | jneI a imm t =>
    exact exec_bit_scan_step hns hhi0 hpc hcode hinv hstep (Or.inl ⟨a, imm, t, rfl⟩)
  | jeqI a imm t =>
    exact exec_bit_scan_step hns hhi0 hpc hcode hinv hstep (Or.inr (Or.inl ⟨a, imm, t, rfl⟩))
  | jtst a imm t =>
    exact exec_bit_scan_step hns hhi0 hpc hcode hinv hstep
      (Or.inr (Or.inr (Or.inl ⟨a, imm, t, rfl⟩)))
  | jntst a imm t =>
    exact exec_bit_scan_step hns hhi0 hpc hcode hinv hstep
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, imm, t, rfl⟩))))
  | jeq a b t =>
    exact exec_bit_scan_step hns hhi0 hpc hcode hinv hstep
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, t, rfl⟩)))))
  | jne a b t =>
    exact exec_bit_scan_step hns hhi0 hpc hcode hinv hstep
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, t, rfl⟩)))))
  | _ => exact opt_none_ne_some hstep

/-! ## 4. Zero-Alloc `runMemBitCore` & `execMemBitKernelHi` Refinement Lemmas -/

private theorem withCheck1_eq {α : Type} {sz1 sz2 : UInt64} (hsz : sz1 = sz2) {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool}
    {f1 : (s : UInt64) → checkAddrRangeU64 sz1 w idx0 nU64 base off disp hasOff off32 = some s →
      Option α}
    {f2 : (s : UInt64) → checkAddrRangeU64 sz2 w idx0 nU64 base off disp hasOff off32 = some s →
      Option α}
    (hf : ∀ s h1 h2, f1 s h1 = f2 s h2) :
    withCheckAddrRangeU64 sz1 w idx0 nU64 base off disp hasOff off32 (fun _ => none) f1 =
      match h : checkAddrRangeU64 sz2 w idx0 nU64 base off disp hasOff off32 with
      | none => none
      | some s => f2 s h := by
  subst hsz; rw [withCheckAddrRangeU64_dite_eq]
  revert f1 f2 hf; generalize checkAddrRangeU64 sz1 w idx0 nU64 base off disp hasOff off32 = r
  cases r with | none => intros; rfl | some s => intro f1 f2 hf; exact hf s rfl rfl

private theorem withCheck2_eq {α : Type} {sz1 sz2 : UInt64} (hsz : sz1 = sz2) {w : MemWidth}
    {idx0 nU64 b1 o1 d1 : UInt64} {ho1 o32_1 : Bool}
    {b2 o2 d2 : UInt64} {ho2 o32_2 : Bool}
    {f1 : (s1 s2 : UInt64) →
      checkAddrRangeU64 sz1 w idx0 nU64 b1 o1 d1 ho1 o32_1 = some s1 →
      checkAddrRangeU64 sz1 w idx0 nU64 b2 o2 d2 ho2 o32_2 = some s2 → Option α}
    {f2 : (s1 s2 : UInt64) →
      checkAddrRangeU64 sz2 w idx0 nU64 b1 o1 d1 ho1 o32_1 = some s1 →
      checkAddrRangeU64 sz2 w idx0 nU64 b2 o2 d2 ho2 o32_2 = some s2 → Option α}
    (hf : ∀ s1 s2 h1a h2a h1b h2b, f1 s1 s2 h1a h2a = f2 s1 s2 h1b h2b) :
    withCheckAddrRangeU64 sz1 w idx0 nU64 b1 o1 d1 ho1 o32_1 (fun _ => none)
        (fun s1 h1 => withCheckAddrRangeU64 sz1 w idx0 nU64 b2 o2 d2 ho2 o32_2 (fun _ => none)
          (fun s2 h2 => f1 s1 s2 h1 h2)) =
      match h1 : checkAddrRangeU64 sz2 w idx0 nU64 b1 o1 d1 ho1 o32_1,
            h2 : checkAddrRangeU64 sz2 w idx0 nU64 b2 o2 d2 ho2 o32_2 with
      | some s1, some s2 => f2 s1 s2 h1 h2
      | _, _ => none := by
  subst hsz; rw [withCheckAddrRangeU64_dite_eq]
  revert f1 f2 hf
  generalize checkAddrRangeU64 sz1 w idx0 nU64 b1 o1 d1 ho1 o32_1 = r1
  cases r1 with
  | none => intros; rfl
  | some s1 =>
    intro f1 f2 hf; dsimp only; rw [withCheckAddrRangeU64_dite_eq]
    revert f1 f2 hf
    generalize checkAddrRangeU64 sz1 w idx0 nU64 b2 o2 d2 ho2 o32_2 = r2
    cases r2 with
    | none => intros; rfl
    | some s2 => intro f1 f2 hf; exact hf s1 s2 rfl rfl rfl rfl

private theorem withCheck3_eq {α : Type} {sz1 sz2 : UInt64} (hsz : sz1 = sz2) {w : MemWidth}
    {idx0 nU64 b1 o1 d1 : UInt64} {ho1 o32_1 : Bool}
    {b2 o2 d2 : UInt64} {ho2 o32_2 : Bool}
    {b3 o3 d3 : UInt64} {ho3 o32_3 : Bool}
    {f1 : (s1 s2 s3 : UInt64) →
      checkAddrRangeU64 sz1 w idx0 nU64 b1 o1 d1 ho1 o32_1 = some s1 →
      checkAddrRangeU64 sz1 w idx0 nU64 b2 o2 d2 ho2 o32_2 = some s2 →
      checkAddrRangeU64 sz1 w idx0 nU64 b3 o3 d3 ho3 o32_3 = some s3 → Option α}
    {f2 : (s1 s2 s3 : UInt64) →
      checkAddrRangeU64 sz2 w idx0 nU64 b1 o1 d1 ho1 o32_1 = some s1 →
      checkAddrRangeU64 sz2 w idx0 nU64 b2 o2 d2 ho2 o32_2 = some s2 →
      checkAddrRangeU64 sz2 w idx0 nU64 b3 o3 d3 ho3 o32_3 = some s3 → Option α}
    (hf : ∀ s1 s2 s3 h1a h2a h3a h1b h2b h3b, f1 s1 s2 s3 h1a h2a h3a = f2 s1 s2 s3 h1b h2b h3b) :
    withCheckAddrRangeU64 sz1 w idx0 nU64 b1 o1 d1 ho1 o32_1 (fun _ => none)
        (fun s1 h1 => withCheckAddrRangeU64 sz1 w idx0 nU64 b2 o2 d2 ho2 o32_2 (fun _ => none)
          (fun s2 h2 => withCheckAddrRangeU64 sz1 w idx0 nU64 b3 o3 d3 ho3 o32_3 (fun _ => none)
            (fun s3 h3 => f1 s1 s2 s3 h1 h2 h3))) =
      match h1 : checkAddrRangeU64 sz2 w idx0 nU64 b1 o1 d1 ho1 o32_1,
            h2 : checkAddrRangeU64 sz2 w idx0 nU64 b2 o2 d2 ho2 o32_2,
            h3 : checkAddrRangeU64 sz2 w idx0 nU64 b3 o3 d3 ho3 o32_3 with
      | some s1, some s2, some s3 => f2 s1 s2 s3 h1 h2 h3
      | _, _, _ => none := by
  subst hsz; rw [withCheckAddrRangeU64_dite_eq]
  revert f1 f2 hf
  generalize checkAddrRangeU64 sz1 w idx0 nU64 b1 o1 d1 ho1 o32_1 = r1
  cases r1 with
  | none => intros; rfl
  | some s1 =>
    intro f1 f2 hf; dsimp only; rw [withCheckAddrRangeU64_dite_eq]
    revert f1 f2 hf
    generalize checkAddrRangeU64 sz1 w idx0 nU64 b2 o2 d2 ho2 o32_2 = r2
    cases r2 with
    | none => intros; rfl
    | some s2 =>
      intro f1 f2 hf; dsimp only; rw [withCheckAddrRangeU64_dite_eq]
      revert f1 f2 hf
      generalize checkAddrRangeU64 sz1 w idx0 nU64 b3 o3 d3 ho3 o32_3 = r3
      cases r3 with
      | none => intros; rfl
      | some s3 => intro f1 f2 hf; exact hf s1 s2 s3 rfl rfl rfl rfl rfl rfl

private theorem withTrip_opt_eq {α : Type} (i0 limVal : UInt64) (incl idx32 isRot : Bool)
    (f1 f2 : UInt64 → UInt64 → Option α) (hf : ∀ n i, f1 n i = f2 n i) :
    withComputeTripCount i0 limVal incl idx32 isRot (fun _ => none) f1 =
      match computeTripCount? i0 limVal incl idx32 isRot with
      | none => none
      | some (n, i) => f2 n i := by
  rw [withComputeTripCount_eq]
  cases computeTripCount? i0 limVal incl idx32 isRot with
  | none => rfl
  | some p => exact hf p.1 p.2

private theorem withTrip_map_eq {α β : Type} (i0 limVal : UInt64) (incl idx32 isRot : Bool)
    (mkFail : Unit → β) (mapRes : Option α → β) (hN : mapRes none = mkFail ())
    (fHi : UInt64 → UInt64 → β) (fCore : UInt64 → UInt64 → Option α)
    (hf : ∀ n i, fHi n i = mapRes (fCore n i)) :
    withComputeTripCount i0 limVal incl idx32 isRot mkFail fHi =
      mapRes (withComputeTripCount i0 limVal incl idx32 isRot (fun _ => none) fCore) := by
  rw [← withComputeTripCount_bind i0 limVal incl idx32 isRot (fun _ => none) mkFail mapRes hN]
  exact congrArg _ (funext fun n => funext fun i => hf n i)

private theorem withCheck_map_eq {α β : Type} {sz : UInt64} {w : MemWidth}
    {idx0 nU64 b o d : UInt64} {ho o32 : Bool}
    {mkFail : Unit → β} {mapRes : Option α → β} (hN : mapRes none = mkFail ())
    {fHi : (s : UInt64) → checkAddrRangeU64 sz w idx0 nU64 b o d ho o32 = some s → β}
    {fCore : (s : UInt64) → checkAddrRangeU64 sz w idx0 nU64 b o d ho o32 = some s → Option α}
    (hf : ∀ s h, fHi s h = mapRes (fCore s h)) :
    withCheckAddrRangeU64 sz w idx0 nU64 b o d ho o32 mkFail fHi =
      mapRes (withCheckAddrRangeU64 sz w idx0 nU64 b o d ho o32 (fun _ => none) fCore) := by
  rw [← withCheckAddrRangeU64_bind sz w idx0 nU64 b o d ho o32 (fun _ => none) mkFail mapRes hN]
  exact congrArg _ (funext fun s => funext fun h => hf s h)

private theorem bit_ite_map_eq {α β : Type} {c : Bool} {t1 e1 : β} {t2 e2 : Option α}
    {mapRes : Option α → β} (ht : t1 = mapRes t2) (he : e1 = mapRes e2) :
    (if c then t1 else e1) = mapRes (if c then t2 else e2) := by
  cases c <;> assumption

private theorem bit_ite_opt_congr {α : Type} {c : Bool} {t1 t2 e1 e2 : Option α}
    (ht : c = true → t1 = t2) (he : c = false → e1 = e2) :
    (if c then t1 else e1) = (if c then t2 else e2) := by
  cases c with | true => exact ht rfl | false => exact he rfl

/-- Canonical `Option`-based unfolding of `runMemBitCore` for soundness proofs. -/
public theorem runMemBitCore_eq_spec (desc : MemBitKernelDesc) (getSlot : Slot → Option UInt64)
    (mem : ByteArray) :
    runMemBitCore desc getSlot mem =
      if hmem : mem.size < USize.size then
        let limOpt : Option UInt64 :=
          match desc.lim with
          | .imm v => some v
          | .slot s => getSlot s
        match getSlot desc.sIdx, limOpt with
        | some i0, some limVal =>
          match computeTripCount? i0 limVal desc.inclusive desc.idx32 desc.isRotated with
          | none => none
          | some (nU64, iEnd) =>
            if nU64 == 0 then
              some (.done, i0, mem)
            else
              let sz : UInt64 := mem.size.toUInt64
              let byteLen : UInt64 := nU64 <<< desc.width.shift.toUInt64
              match desc.op with
              | .bitScan pred arr arg _ =>
                match evalBitAddrSpec? getSlot mem hmem arr, evalInvExpr getSlot mem hmem arg with
                | some (arrBase, arrOff), some argVal =>
                  match harr : checkAddrRangeU64 sz desc.width i0 nU64 arrBase arrOff
                      arr.disp arr.off?.isSome arr.off32 with
                  | none => none
                  | some arrStart =>
                    have hfitA : arrStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem harr
                    have hUszA : arrStart.toUSize.toNat = arrStart.toNat :=
                      bit_start_toUSize hmem hfitA
                    match membitScanLoopCore desc.width pred argVal arrStart.toUSize 0 nU64.toNat
                        mem hmem (by rw [hUszA]; exact hfitA) with
                    | some k => some (.found, i0 + UInt64.ofNat k, mem)
                    | none => some (.done, iEnd, mem)
                | _, _ => none
              | .memcpy src =>
                match desc.dst? with
                | none => none
                | some dst =>
                  match evalBitAddrSpec? getSlot mem hmem dst,
                        evalBitAddrSpec? getSlot mem hmem src with
                  | some (dstBase, dstOff), some (srcBase, srcOff) =>
                    match _hdst : checkAddrRangeU64 sz desc.width i0 nU64 dstBase dstOff
                        dst.disp dst.off?.isSome dst.off32,
                          _hsrc : checkAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
                        src.disp src.off?.isSome src.off32 with
                    | some dstStart, some srcStart =>
                      if checkNoOverlapU64 dstStart srcStart byteLen &&
                          bitAddrDisjRange getSlot dstStart byteLen dst &&
                          bitAddrDisjRange getSlot dstStart byteLen src then
                        some (.done, iEnd, runMemCpy desc.width dstStart srcStart nU64.toNat mem)
                      else none
                    | _, _ => none
                  | _, _ => none
              | .bitUnary op src mask =>
                match desc.dst? with
                | none => none
                | some dst =>
                  match evalBitAddrSpec? getSlot mem hmem dst,
                        evalBitAddrSpec? getSlot mem hmem src,
                        evalInvExpr getSlot mem hmem mask with
                  | some (dstBase, dstOff), some (srcBase, srcOff), some maskVal =>
                    match hdst : checkAddrRangeU64 sz desc.width i0 nU64 dstBase dstOff
                        dst.disp dst.off?.isSome dst.off32,
                          hsrc : checkAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
                        src.disp src.off?.isSome src.off32 with
                    | some dstStart, some srcStart =>
                      if bitAddrDisjRange getSlot dstStart byteLen dst &&
                          bitAddrDisjRange getSlot dstStart byteLen src &&
                          invExprDisjRange getSlot dstStart byteLen mask then
                        have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fit hmem hdst
                        have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fit hmem hsrc
                        have hUszD : dstStart.toUSize.toNat = dstStart.toNat :=
                          bit_start_toUSize hmem hfitD
                        have hUszS : srcStart.toUSize.toNat = srcStart.toNat :=
                          bit_start_toUSize hmem hfitS
                        some (.done, iEnd, membitUnaryLoopCore desc.width op maskVal
                          dstStart.toUSize srcStart.toUSize nU64.toNat mem hmem
                          (by rw [hUszD]; exact hfitD) (by rw [hUszS]; exact hfitS))
                      else none
                    | _, _ => none
                  | _, _, _ => none
              | .bitBinary op srcA srcB =>
                match desc.dst? with
                | none => none
                | some dst =>
                  match evalBitAddrSpec? getSlot mem hmem dst,
                        evalBitAddrSpec? getSlot mem hmem srcA,
                        evalBitAddrSpec? getSlot mem hmem srcB with
                  | some (dstBase, dstOff), some (aBase, aOff), some (bBase, bOff) =>
                    match hdst : checkAddrRangeU64 sz desc.width i0 nU64 dstBase dstOff
                        dst.disp dst.off?.isSome dst.off32,
                          hA : checkAddrRangeU64 sz desc.width i0 nU64 aBase aOff
                        srcA.disp srcA.off?.isSome srcA.off32,
                          hB : checkAddrRangeU64 sz desc.width i0 nU64 bBase bOff
                        srcB.disp srcB.off?.isSome srcB.off32 with
                    | some dstStart, some aStart, some bStart =>
                      if bitAddrDisjRange getSlot dstStart byteLen dst &&
                          bitAddrDisjRange getSlot dstStart byteLen srcA &&
                          bitAddrDisjRange getSlot dstStart byteLen srcB then
                        have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fit hmem hdst
                        have hfitA : aStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fit hmem hA
                        have hfitB : bStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fit hmem hB
                        have hUszD : dstStart.toUSize.toNat = dstStart.toNat :=
                          bit_start_toUSize hmem hfitD
                        have hUszA : aStart.toUSize.toNat = aStart.toNat :=
                          bit_start_toUSize hmem hfitA
                        have hUszB : bStart.toUSize.toNat = bStart.toNat :=
                          bit_start_toUSize hmem hfitB
                        some (.done, iEnd, membitBinaryLoopCore desc.width op
                          dstStart.toUSize aStart.toUSize bStart.toUSize nU64.toNat mem hmem
                          (by rw [hUszD]; exact hfitD) (by rw [hUszA]; exact hfitA)
                          (by rw [hUszB]; exact hfitB))
                      else none
                    | _, _, _ => none
                  | _, _, _ => none
        | _, _ => none
      else none := by
  unfold runMemBitCore
  by_cases hmem : mem.size < USize.size
  · rw [dite_eq_left hmem, dite_eq_left hmem]
    have hszEq := membitU64Size_eq hmem
    cases getSlot desc.sIdx with
    | none => rfl
    | some i0 =>
      dsimp only
      have hlim : ∀ (f : UInt64 → Option (MemBitExit × UInt64 × ByteArray))
          (g : UInt64 → UInt64 → Option (MemBitExit × UInt64 × ByteArray)),
          (∀ v, f v = g i0 v) →
          (match desc.lim with
           | .imm v => f v
           | .slot s => match getSlot s with | none => none | some v => f v) =
          (match some i0, (match desc.lim with | .imm v => some v | .slot s => getSlot s) with
           | some i0', some v => g i0' v
           | _, _ => none) := fun f g hfg => by
        cases desc.lim with
        | imm v => exact hfg v
        | slot s => dsimp only; cases getSlot s with | none => rfl | some v => exact hfg v
      refine hlim _ _ fun limVal => ?_
      refine withTrip_opt_eq i0 limVal desc.inclusive desc.idx32 desc.isRotated _ _
        fun nU64 iEnd => ?_
      by_cases hn0 : (nU64 == 0) = true
      · rw [ite_eq_left hn0, ite_eq_left hn0]
      · rw [ite_eq_right hn0, ite_eq_right hn0]
        cases desc.op with
        | bitScan pred arr arg _ =>
          dsimp only
          cases evalBitAddrSpec? getSlot mem hmem arr with
          | none => rfl
          | some pArr =>
            cases evalInvExpr getSlot mem hmem arg with
            | none => rfl
            | some argVal =>
              dsimp only
              refine withCheck1_eq hszEq fun arrStart _ harr' => ?_
              have hfitA := checkAddrRangeU64_fit hmem harr'
              exact bit_scan_left_eq hmem hfitA (bit_start_toUSize hmem hfitA)
                (bit_rem_lt_usize hmem hfitA)
        | memcpy src =>
          dsimp only
          cases desc.dst? with
          | none => rfl
          | some dst =>
            dsimp only
            cases evalBitAddrSpec? getSlot mem hmem dst with
            | none => rfl
            | some pD =>
              cases evalBitAddrSpec? getSlot mem hmem src with
              | none => rfl
              | some pS =>
                dsimp only
                refine withCheck2_eq hszEq fun dstStart srcStart hdst hsrc _ _ => ?_
                by_cases hcond :
                    (checkNoOverlapU64 dstStart srcStart (nU64 <<< desc.width.shift.toUInt64) &&
                      bitAddrDisjRange getSlot dstStart (nU64 <<< desc.width.shift.toUInt64) dst &&
                      bitAddrDisjRange getSlot dstStart (nU64 <<< desc.width.shift.toUInt64) src) =
                      true
                · rw [ite_eq_left hcond, ite_eq_left hcond]
                  have hno := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcond).1).1
                  have hcpy := bit_cpy_eq desc i0 nU64 dstStart srcStart mem hmem hdst hsrc hno
                  by_cases heq : (dstStart == srcStart) = true
                  · rw [ite_eq_left heq] at hcpy ⊢
                    exact congrArg (fun m => some (MemBitExit.done, iEnd, m)) hcpy
                  · rw [ite_eq_right heq] at hcpy ⊢
                    exact congrArg (fun m => some (MemBitExit.done, iEnd, m)) hcpy
                · rw [ite_eq_right hcond, ite_eq_right hcond]
        | bitUnary op src mask =>
          dsimp only
          cases desc.dst? with
          | none => rfl
          | some dst =>
            dsimp only
            cases evalBitAddrSpec? getSlot mem hmem dst with
            | none => rfl
            | some pD =>
              cases evalBitAddrSpec? getSlot mem hmem src with
              | none => rfl
              | some pS =>
                cases evalInvExpr getSlot mem hmem mask with
                | none => rfl
                | some maskVal =>
                  dsimp only
                  refine withCheck2_eq hszEq fun _ _ _ _ _ _ =>
                    bit_ite_opt_congr (fun _ => rfl) (fun _ => rfl)
        | bitBinary op srcA srcB =>
          dsimp only
          cases desc.dst? with
          | none => rfl
          | some dst =>
            dsimp only
            cases evalBitAddrSpec? getSlot mem hmem dst with
            | none => rfl
            | some pD =>
              cases evalBitAddrSpec? getSlot mem hmem srcA with
              | none => rfl
              | some pA =>
                cases evalBitAddrSpec? getSlot mem hmem srcB with
                | none => rfl
                | some pB =>
                  dsimp only
                  refine withCheck3_eq hszEq fun _ _ _ _ _ _ _ _ _ =>
                    bit_ite_opt_congr (fun _ => rfl) (fun _ => rfl)
  · rw [dite_eq_right hmem, dite_eq_right hmem]

public theorem execMemBitKernelHi_eq (desc : MemBitKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execMemBitKernelHi desc hi mem hhi =
      if hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size then
        match runMemBitCore desc (getSlotHiD hi hhi) mem with
        | none => .fallback hi mem
        | some (ex, iEnd, mem') =>
          .ok ex (Frame.set hi desc.sIdx iEnd hsIdx hhi) mem'
      else .fallback hi mem := by
  unfold execMemBitKernelHi
  by_cases hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size
  · have hdPos : ∀ {α : Type} (P : desc.sIdx.toNat * 8 + 7 < hi.size → α)
        (Q : ¬ desc.sIdx.toNat * 8 + 7 < hi.size → α),
        @dite α (desc.sIdx.toNat * 8 + 7 < hi.size) (decMemBitSlotOk hi hhi desc.sIdx) P Q =
          P hsIdx := fun P Q => by
      cases decMemBitSlotOk hi hhi desc.sIdx with
      | isTrue _ => rfl | isFalse h => exact absurd hsIdx h
    rw [hdPos, dite_eq_left hsIdx]
    unfold withMemBitHiCPS runMemBitCore
    by_cases hmem : mem.size < USize.size
    · rw [dite_eq_left hmem, dite_eq_left hmem]
      have hgetSIdx : getSlotHiD hi hhi desc.sIdx = some (Frame.get hi desc.sIdx hsIdx hhi) := by
        unfold getSlotHiD; rw [dite_eq_left hsIdx]
      rw [hgetSIdx]; dsimp only
      let mapRes : Option (MemBitExit × UInt64 × ByteArray) → KernelLinOut MemBitExit := fun r =>
        match r with
        | none => .fallback hi mem
        | some (ex, iEnd, mem') => .ok ex (Frame.set hi desc.sIdx iEnd hsIdx hhi) mem'
      let mkFail : Unit → KernelLinOut MemBitExit := fun _ => .fallback hi mem
      have hlim : ∀ (fHi : UInt64 → KernelLinOut MemBitExit)
          (fCore : UInt64 → Option (MemBitExit × UInt64 × ByteArray)),
          (∀ v, fHi v = mapRes (fCore v)) →
          (match desc.lim with
           | .imm v => fHi v
           | .slot s =>
             if hs : membitSlotByteOkU hi.usize s = true then
               fHi (Frame.get hi s ((membitSlotByteOkU_iff hhi s).mp hs) hhi)
             else mkFail ()) =
          mapRes (match desc.lim with
           | .imm v => fCore v
           | .slot s => match getSlotHiD hi hhi s with | none => none | some v => fCore v) :=
        fun fHi fCore hfg => by
          cases desc.lim with
          | imm v => exact hfg v
          | slot s =>
            dsimp only
            by_cases hs : membitSlotByteOkU hi.usize s = true
            · have hs' := (membitSlotByteOkU_iff hhi s).mp hs
              have hg : getSlotHiD hi hhi s = some (Frame.get hi s hs' hhi) := by
                unfold getSlotHiD; rw [dite_eq_left hs']
              rw [dite_eq_left hs, hg]; exact hfg _
            · have hs' : ¬ s.toNat * 8 + 7 < hi.size :=
                fun h => hs ((membitSlotByteOkU_iff hhi s).mpr h)
              have hg : getSlotHiD hi hhi s = none := by
                unfold getSlotHiD; rw [dite_eq_right hs']
              rw [dite_eq_right hs, hg]
      refine hlim _ _ fun limVal =>
        withTrip_map_eq _ limVal desc.inclusive desc.idx32 desc.isRotated mkFail mapRes rfl
          _ _ fun nU64 iEnd => ?_
      by_cases hn0 : (nU64 == 0) = true
      · rw [ite_eq_left hn0, ite_eq_left hn0]
      · rw [ite_eq_right hn0, ite_eq_right hn0]
        cases desc.op with
        | bitScan pred arr arg _ =>
          dsimp only; rw [withBitAddrSpecHi_eq]
          cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem arr with
          | none => rfl
          | some pArr =>
            dsimp only; rw [withEvalInvExprHi_eq]
            cases evalInvExpr (getSlotHiD hi hhi) mem hmem arg with
            | none => rfl
            | some argVal =>
              dsimp only
              exact withCheck_map_eq rfl fun _ _ => bit_ite_map_eq rfl rfl
        | memcpy src =>
          dsimp only
          cases desc.dst? with
          | none => rfl
          | some dst =>
            dsimp only; rw [withBitAddrSpecHi_eq]
            cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem dst with
            | none => rfl
            | some pD =>
              dsimp only; rw [withBitAddrSpecHi_eq]
              cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem src with
              | none => rfl
              | some pS =>
                dsimp only
                refine withCheck_map_eq rfl fun _ _ => withCheck_map_eq rfl fun _ _ => ?_
                rw [bitAddrDisjHi_eq, bitAddrDisjHi_eq]
                exact bit_ite_map_eq (bit_ite_map_eq rfl rfl) rfl
        | bitUnary op src mask =>
          dsimp only
          cases desc.dst? with
          | none => rfl
          | some dst =>
            dsimp only; rw [withBitAddrSpecHi_eq]
            cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem dst with
            | none => rfl
            | some pD =>
              dsimp only; rw [withBitAddrSpecHi_eq]
              cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem src with
              | none => rfl
              | some pS =>
                dsimp only; rw [withEvalInvExprHi_eq]
                cases evalInvExpr (getSlotHiD hi hhi) mem hmem mask with
                | none => rfl
                | some maskVal =>
                  dsimp only
                  refine withCheck_map_eq rfl fun _ _ => withCheck_map_eq rfl fun _ _ => ?_
                  rw [bitAddrDisjHi_eq, bitAddrDisjHi_eq, invExprDisjHi_eq]
                  exact bit_ite_map_eq rfl rfl
        | bitBinary op srcA srcB =>
          dsimp only
          cases desc.dst? with
          | none => rfl
          | some dst =>
            dsimp only; rw [withBitAddrSpecHi_eq]
            cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem dst with
            | none => rfl
            | some pD =>
              dsimp only; rw [withBitAddrSpecHi_eq]
              cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem srcA with
              | none => rfl
              | some pA =>
                dsimp only; rw [withBitAddrSpecHi_eq]
                cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem srcB with
                | none => rfl
                | some pB =>
                  dsimp only
                  refine withCheck_map_eq rfl fun _ _ =>
                    withCheck_map_eq rfl fun _ _ =>
                    withCheck_map_eq rfl fun _ _ => ?_
                  rw [bitAddrDisjHi_eq, bitAddrDisjHi_eq, bitAddrDisjHi_eq]
                  exact bit_ite_map_eq rfl rfl
    · rw [dite_eq_right hmem, dite_eq_right hmem]
  · have hdNeg : ∀ {α : Type} (P : desc.sIdx.toNat * 8 + 7 < hi.size → α)
        (Q : ¬ desc.sIdx.toNat * 8 + 7 < hi.size → α),
        @dite α (desc.sIdx.toNat * 8 + 7 < hi.size) (decMemBitSlotOk hi hhi desc.sIdx) P Q =
          Q hsIdx := fun P Q => by
      cases decMemBitSlotOk hi hhi desc.sIdx with
      | isTrue h => exact absurd h hsIdx | isFalse _ => rfl
    rw [hdNeg, dite_eq_right hsIdx]

end LeanQbe.T.FastInterp
