/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Leb128Kernel
public import LeanQbe.T.FastInterp.KernelProofBase

/-!
# End-to-End Soundness Proofs for `Leb128Kernel` (`LeanQbe.T.FastInterp.Leb128KernelLemmas`)

Proves soundness (`<= std3`, `0` `sorry`, `0` warnings) of generic `Leb128Kernel` (`scanLeb128U64`,
`scanLeb128I64`, unrotated & rotated loops, optional SLEB128 sign-extension tail) against
`PackedStepRel` and `VM.stepSafe`, standardized on `KernelProofBase` (`vmStep0`, `LocalSteps`,
`getSlotD`, `setSlot_opaque`, `checkKernelSideTable_sound_of`).
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

/-! ## 1. Pointer, PC-Arithmetic, CPS & Single-Step Helpers -/

private theorem lIte_eq {α : Type} {d : Slot} {a b : α} : (if d = d then a else b) = a :=
  ite_eq_left rfl

private theorem lIte_ne {α : Type} {s d : Slot} {a b : α} (h : s ≠ d) :
    (if s = d then a else b) = b := ite_eq_right h

private theorem u64_toUSize_eq {mem : ByteArray} (hmem : mem.size < USize.size)
    {ptr : UInt64} (hptr : ptr.toNat < mem.size) :
    ptr.toUSize.toNat = ptr.toNat := by
  rw [UInt64.toNat_toUSize, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (Nat.lt_trans hptr hmem)]

private theorem ld1_eq_getElem {mem : ByteArray} (hmem : mem.size < USize.size)
    {ptr : UInt64} (hptr : ptr.toNat < mem.size) (h : ptr.toUSize.toNat < mem.size) :
    ld1 mem ptr.toUSize h = (mem[ptr.toNat]'hptr).toUInt64 := by
  unfold ld1; congr 1
  simp only [ByteArray.uget, ByteArray.getElem_eq_getElem_data]
  have heq := u64_toUSize_eq hmem hptr
  have hcongr : ∀ {a b : Nat} (ha : a < mem.data.size) (hb : b < mem.data.size),
      a = b → mem.data[a]'ha = mem.data[b]'hb := fun _ _ e => by subst e; rfl
  exact hcongr h hptr heq

private theorem pc_step_off {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat} {pc : USize}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size) :
    (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  have hlt : pc.toNat + 1 < P.code.size := by
    rw [hpc, Nat.add_assoc]; exact (hcode (off + 1) hnext).1
  rw [pc_add1_toNat hwf hlt, hpc, Nat.add_assoc]

private theorem tgt_toNat {entry off : Nat} {tgt : UInt32}
    (hle : entry ≤ tgt.toNat) (hsub : tgt.toNat - entry = off) :
    tgt.toUSize.toNat = entry + off := by
  rw [UInt32.toNat_toUSize, ← hsub, Nat.add_sub_of_le hle]

private theorem off_lt_add {off a b sz : Nat} (h : off + b < sz) (hle : a ≤ b) :
    off + a < sz := Nat.lt_of_le_of_lt (Nat.add_le_add_left hle off) h

private theorem pc_step_k {P : Prog} {fn : FnInfo} {slice : Array Instr} {off k : Nat} {pc : USize}
    (hwf : Prog.wf P = true)
    (hcode : ∀ j, j < slice.size → fn.entry.toNat + j < P.code.size ∧
      P.code[fn.entry.toNat + j]? = slice[j]?)
    (hpc : pc.toNat = fn.entry.toNat + (off + k)) (hnext : off + (k + 1) < slice.size) :
    (pc + 1).toNat = fn.entry.toNat + (off + (k + 1)) := by
  have hlt : pc.toNat + 1 < P.code.size := by
    rw [hpc, Nat.add_assoc, Nat.add_assoc]; exact (hcode (off + (k + 1)) hnext).1
  rw [pc_add1_toNat hwf hlt, hpc, Nat.add_assoc, Nat.add_assoc]

private theorem some_ite_elim {p : Prop} [Decidable p] {α : Type} {y : α} {R : Prop}
    {t : Option α} (h : (if p then t else none) = some y) (k : p → t = some y → R) : R := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact k hp h
  · rw [ite_eq_right hp] at h; cases h

private theorem some_dite_elim {p : Prop} [Decidable p] {α : Type} {y : α} {R : Prop}
    {t : p → Option α} (h : (if hp : p then t hp else none) = some y)
    (k : ∀ hp : p, t hp = some y → R) : R := by
  by_cases hp : p
  · rw [dite_eq_left hp] at h; exact k hp h
  · rw [dite_eq_right hp] at h; cases h

private theorem some_ite_dite4 {p1 p2 p3 p4 p5 : Prop}
    [Decidable p1] [Decidable p2] [Decidable p3] [Decidable p4] [Decidable p5]
    {α : Type} {y : α} {R : Prop} {t : p2 → p3 → p4 → p5 → Option α}
    (h : (if p1 then if h2 : p2 then if h3 : p3 then if h4 : p4 then if h5 : p5 then
      t h2 h3 h4 h5 else none else none else none else none else none) = some y)
    (k : ∀ (_ : p1) h2 h3 h4 h5, t h2 h3 h4 h5 = some y → R) : R :=
  some_ite_elim h fun h1 h => some_dite_elim h fun h2 h => some_dite_elim h fun h3 h =>
    some_dite_elim h fun h4 h => some_dite_elim h fun h5 h => k h1 h2 h3 h4 h5 h

/-- Slots outside `{sPtr, sAcc, sSh, sByte, sLo, sTmp}` are preserved. -/
private def LebUntouched (d : Leb128KernelDesc) (s : Slot) : Prop :=
  s ≠ d.sPtr ∧ s ≠ d.sAcc ∧ s ≠ d.sSh ∧ s ≠ d.sByte ∧ s ≠ d.sLo ∧ s ≠ d.sTmp

private theorem step_movI {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {d : Slot} {imm : UInt64} {pc : USize} {hi mem : ByteArray}
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hd : d.toNat < fn.numSlots.toNat)
    (hpc : pc.toNat = fn.entry.toNat + off) (hins : slice[off]? = some (.movI d imm)) :
    ∃ hi', LocalSteps P pc hi mem (pc + 1) hi' mem ∧ hi'.size = hi.size ∧
      ∀ s, getSlotD hi' s = if s = d then imm else getSlotD hi s := by
  obtain ⟨hpcLt, hc⟩ := code_at_pc hcode hpc hins
  have hOk := slotOk_of_lt hns hd
  obtain ⟨hi', hEq, hsz, hg⟩ := setSlot_opaque (v := imm) hOk hhi
  exact ⟨hi', .one hpcLt hmem hhi hc rfl hOk (by dsimp only [vmStep0, VM.stepSafeAux]; rw [hEq]),
    hsz, hg⟩

private theorem step_addI_all1 {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {d a : Slot} {imm : UInt64} {pc : USize} {hi mem : ByteArray}
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hd : d.toNat < fn.numSlots.toNat)
    (ha : a.toNat < fn.numSlots.toNat) (hpc : pc.toNat = fn.entry.toNat + off)
    (hins : slice[off]? = some (.addI d a imm 0xffffffffffffffff)) :
    ∃ hi', LocalSteps P pc hi mem (pc + 1) hi' mem ∧ hi'.size = hi.size ∧
      ∀ s, getSlotD hi' s = if s = d then getSlotD hi a + imm else getSlotD hi s := by
  obtain ⟨hpcLt, hc⟩ := code_at_pc hcode hpc hins
  have hOkD := slotOk_of_lt hns hd; have hOkA := slotOk_of_lt hns ha
  obtain ⟨hi', hEq, hsz, hg⟩ := setSlot_opaque (v := getSlotD hi a + imm) hOkD hhi
  exact ⟨hi', .one hpcLt hmem hhi hc rfl ⟨hOkD, hOkA⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq hOkA hhi, u64_and_allOnes_eq, hEq]), hsz, hg⟩

private theorem step_andI {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {d a : Slot} {mask : UInt64} {pc : USize} {hi mem : ByteArray}
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hd : d.toNat < fn.numSlots.toNat)
    (ha : a.toNat < fn.numSlots.toNat) (hpc : pc.toNat = fn.entry.toNat + off)
    (hins : slice[off]? = some (.andI d a mask)) :
    ∃ hi', LocalSteps P pc hi mem (pc + 1) hi' mem ∧ hi'.size = hi.size ∧
      ∀ s, getSlotD hi' s = if s = d then getSlotD hi a &&& mask else getSlotD hi s := by
  obtain ⟨hpcLt, hc⟩ := code_at_pc hcode hpc hins
  have hOkD := slotOk_of_lt hns hd; have hOkA := slotOk_of_lt hns ha
  obtain ⟨hi', hEq, hsz, hg⟩ := setSlot_opaque (v := getSlotD hi a &&& mask) hOkD hhi
  exact ⟨hi', .one hpcLt hmem hhi hc rfl ⟨hOkD, hOkA⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq hOkA hhi, hEq]), hsz, hg⟩

private theorem step_shlM_u64 {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {d a b : Slot} {pc : USize} {hi mem : ByteArray}
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hd : d.toNat < fn.numSlots.toNat)
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (hpc : pc.toNat = fn.entry.toNat + off)
    (hins : slice[off]? = some (.shlM d a b 64 0xffffffffffffffff)) :
    ∃ hi', LocalSteps P pc hi mem (pc + 1) hi' mem ∧ hi'.size = hi.size ∧
      ∀ s, getSlotD hi' s = if s = d then getSlotD hi a <<< getSlotD hi b else getSlotD hi s := by
  obtain ⟨hpcLt, hc⟩ := code_at_pc hcode hpc hins
  have hOkD := slotOk_of_lt hns hd
  have hOkA := slotOk_of_lt hns ha; have hOkB := slotOk_of_lt hns hb
  obtain ⟨hi', hEq, hsz, hg⟩ := setSlot_opaque (v := getSlotD hi a <<< getSlotD hi b) hOkD hhi
  exact ⟨hi', .one hpcLt hmem hhi hc rfl ⟨hOkD, hOkA, hOkB⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq hOkA hhi, ← getSlotD_eq hOkB hhi,
          u64_and_allOnes_eq, show (64 : UInt8).toUInt64 = 64 from rfl, u64_shl_mod64, hEq]),
    hsz, hg⟩

private theorem step_or_comm {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {d a b : Slot} {pc : USize} {hi mem : ByteArray}
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hd : d.toNat < fn.numSlots.toNat)
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (hpc : pc.toNat = fn.entry.toNat + off)
    (hins : slice[off]? = some (.or d a b) ∨ slice[off]? = some (.or d b a)) :
    ∃ hi', LocalSteps P pc hi mem (pc + 1) hi' mem ∧ hi'.size = hi.size ∧
      ∀ s, getSlotD hi' s = if s = d then getSlotD hi a ||| getSlotD hi b else getSlotD hi s := by
  have hOkD := slotOk_of_lt hns hd
  have hOkA := slotOk_of_lt hns ha; have hOkB := slotOk_of_lt hns hb
  obtain ⟨hi', hEq, hsz, hg⟩ := setSlot_opaque (v := getSlotD hi a ||| getSlotD hi b) hOkD hhi
  refine ⟨hi', ?_, hsz, hg⟩
  rcases hins with h | h
  · obtain ⟨hpcLt, hc⟩ := code_at_pc hcode hpc h
    exact .one hpcLt hmem hhi hc rfl ⟨hOkD, hOkA, hOkB⟩
      (by dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq hOkA hhi, ← getSlotD_eq hOkB hhi, hEq])
  · obtain ⟨hpcLt, hc⟩ := code_at_pc hcode hpc h
    exact .one hpcLt hmem hhi hc rfl ⟨hOkD, hOkB, hOkA⟩
      (by dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq hOkA hhi, ← getSlotD_eq hOkB hhi, UInt64.or_comm, hEq])

private theorem step_cmpI_ult {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {d a : Slot} {bound : UInt64} {pc : USize} {hi mem : ByteArray}
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hd : d.toNat < fn.numSlots.toNat)
    (ha : a.toNat < fn.numSlots.toNat) (hpc : pc.toNat = fn.entry.toNat + off)
    (hins : slice[off]? = some (.cmpI 2 d a bound 0)) :
    ∃ hi', LocalSteps P pc hi mem (pc + 1) hi' mem ∧ hi'.size = hi.size ∧
      ∀ s, getSlotD hi' s =
        if s = d then (decide (getSlotD hi a < bound)).toUInt64 else getSlotD hi s := by
  obtain ⟨hpcLt, hc⟩ := code_at_pc hcode hpc hins
  have hOkD := slotOk_of_lt hns hd; have hOkA := slotOk_of_lt hns ha
  obtain ⟨hi', hEq, hsz, hg⟩ :=
    setSlot_opaque (v := (decide (getSlotD hi a < bound)).toUInt64) hOkD hhi
  exact ⟨hi', .one hpcLt hmem hhi hc rfl ⟨hOkD, hOkA⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq hOkA hhi, vmEvalCmp_ult, hEq]), hsz, hg⟩

private theorem step_ld1_ff {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {d p : Slot} {pc : USize} {hi mem : ByteArray}
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hd : d.toNat < fn.numSlots.toNat)
    (hp : p.toNat < fn.numSlots.toNat) (hpc : pc.toNat = fn.entry.toNat + off)
    (hins : slice[off]? = some (.ld1 d p 0xff))
    (hptrIn : (getSlotD hi p).toNat < mem.size) :
    ∃ hi', LocalSteps P pc hi mem (pc + 1) hi' mem ∧ hi'.size = hi.size ∧
      ∀ s, getSlotD hi' s =
        if s = d then (mem[(getSlotD hi p).toNat]'hptrIn).toUInt64 else getSlotD hi s := by
  obtain ⟨hpcLt, hc⟩ := code_at_pc hcode hpc hins
  have hOkD := slotOk_of_lt hns hd; have hOkP := slotOk_of_lt hns hp
  have hge := getSlotD_eq hOkP hhi
  have hptrUsz : (Frame.get hi p hOkP hhi).toUSize.toNat < mem.size := by
    rw [← hge, u64_toUSize_eq hmem hptrIn]; exact hptrIn
  have hvB : (ld1 mem (Frame.get hi p hOkP hhi).toUSize hptrUsz) &&& 0xff =
      (mem[(getSlotD hi p).toNat]'hptrIn).toUInt64 := by
    have hptrIn' : (Frame.get hi p hOkP hhi).toNat < mem.size := hge ▸ hptrIn
    have hcongr : ∀ {a c : Nat} (ha : a < mem.size) (hc : c < mem.size),
        a = c → mem[a]'ha = mem[c]'hc := fun _ _ e => by subst e; rfl
    rw [(ld1_eq_getElem hmem hptrIn' hptrUsz).trans
      (congrArg UInt8.toUInt64 (hcongr hptrIn' hptrIn (congrArg UInt64.toNat hge.symm))),
      u8_toUInt64_and_ff]
  obtain ⟨hi', hEq, hsz, hg⟩ :=
    setSlot_opaque (v := (mem[(getSlotD hi p).toNat]'hptrIn).toUInt64) hOkD hhi
  exact ⟨hi', .one hpcLt hmem hhi hc rfl ⟨hOkD, hOkP, fun _ _ => hptrUsz⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [hvB, hEq]), hsz, hg⟩

private theorem step_jntst_u8 {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {s : Slot} {mask b : UInt8} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hs : s.toNat < fn.numSlots.toNat)
    (hpc : pc.toNat = fn.entry.toNat + off) (hins : slice[off]? = some (.jntst s mask.toUInt64 tgt))
    (hval : getSlotD hi s = b.toUInt64) :
    LocalSteps P pc hi mem (if (b &&& mask) == 0 then tgt.toUSize else pc + 1) hi mem := by
  obtain ⟨hpcLt, hc⟩ := code_at_pc hcode hpc hins
  have hOk := slotOk_of_lt hns hs
  have hbit : ((Frame.get hi s hOk hhi &&& mask.toUInt64) == 0) = ((b &&& mask) == 0) := by
    rw [← getSlotD_eq hOk hhi, hval]; exact u8_and_eq_zero_iff_u64 b mask
  exact .one hpcLt hmem hhi hc rfl hOk
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [hbit])

private theorem step_jtst_u8 {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {s : Slot} {mask b : UInt8} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hs : s.toNat < fn.numSlots.toNat)
    (hpc : pc.toNat = fn.entry.toNat + off) (hins : slice[off]? = some (.jtst s mask.toUInt64 tgt))
    (hval : getSlotD hi s = b.toUInt64) :
    LocalSteps P pc hi mem (if (b &&& mask) == 0 then pc + 1 else tgt.toUSize) hi mem := by
  obtain ⟨hpcLt, hc⟩ := code_at_pc hcode hpc hins
  have hOk := slotOk_of_lt hns hs
  have hbit : ((Frame.get hi s hOk hhi &&& mask.toUInt64) == 0) = ((b &&& mask) == 0) := by
    rw [← getSlotD_eq hOk hhi, hval]; exact u8_and_eq_zero_iff_u64 b mask
  exact .one hpcLt hmem hhi hc rfl hOk
    (by dsimp only [vmStep0, VM.stepSafeAux]; simp only [bne, hbit]
        cases ((b &&& mask) == 0) <;> simp)

private theorem step_jeqI_bool {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {s : Slot} {tgt : UInt32} {pc : USize} {hi mem : ByteArray} {p : Prop} [Decidable p]
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hs : s.toNat < fn.numSlots.toNat)
    (hpc : pc.toNat = fn.entry.toNat + off) (hins : slice[off]? = some (.jeqI s 0 tgt))
    (hval : getSlotD hi s = (decide p).toUInt64) :
    LocalSteps P pc hi mem (if p then pc + 1 else tgt.toUSize) hi mem := by
  obtain ⟨hpcLt, hc⟩ := code_at_pc hcode hpc hins
  have hOk := slotOk_of_lt hns hs
  exact .one hpcLt hmem hhi hc rfl hOk
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq hOk hhi, hval]
        by_cases hp : p
        · rw [decide_eq_true hp, ite_eq_left hp,
            show ((true.toUInt64 == 0) = false) by decide, ite_eq_right Bool.false_ne_true]
        · rw [decide_eq_false hp, ite_eq_right hp,
            show ((false.toUInt64 == 0) = true) by decide, ite_eq_left rfl])

private theorem step_jnz_bool {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {s : Slot} {tgt : UInt32} {pc : USize} {hi mem : ByteArray} {p : Prop} [Decidable p]
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hs : s.toNat < fn.numSlots.toNat)
    (hpc : pc.toNat = fn.entry.toNat + off) (hins : slice[off]? = some (.jnz s tgt))
    (hval : getSlotD hi s = (decide p).toUInt64) :
    LocalSteps P pc hi mem (if p then tgt.toUSize else pc + 1) hi mem := by
  obtain ⟨hpcLt, hc⟩ := code_at_pc hcode hpc hins
  have hOk := slotOk_of_lt hns hs
  exact .one hpcLt hmem hhi hc rfl hOk
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq hOk hhi, hval]
        by_cases hp : p
        · rw [decide_eq_true hp, ite_eq_left hp,
            show ((true.toUInt64 != 0) = true) by decide, ite_eq_left rfl]
        · rw [decide_eq_false hp, ite_eq_right hp,
            show ((false.toUInt64 != 0) = false) by decide, ite_eq_right Bool.false_ne_true])

/-- Shared 2-instruction `addI sSh sSh 7; cmpI 2 sTmp sSh bound 0` sequence used across
SLEB128 tail, rotated continuation, and unrotated continuation. -/
private theorem exec_addSh_cmp {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {off : Nat} {d : Leb128KernelDesc} {bound : UInt64}
    {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hvp : LebValProps fn.numSlots.toNat liveIn d)
    (hadd : slice[off]? = some (.addI d.sSh d.sSh 7 0xffffffffffffffff))
    (hcmp : slice[off + 1]? = some (.cmpI 2 d.sTmp d.sSh bound 0))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 2 < slice.size) :
    let sh1 := getSlotD hi d.sSh + 7
    ∃ hi', (pc + 1 + 1).toNat = fn.entry.toNat + (off + 2) ∧
      LocalSteps P pc hi mem (pc + 1 + 1) hi' mem ∧ hi'.size = hi.size ∧
      getSlotD hi' d.sSh = sh1 ∧
      getSlotD hi' d.sTmp = (decide (sh1 < bound)).toUInt64 ∧
      getSlotD hi' d.sPtr = getSlotD hi d.sPtr ∧
      getSlotD hi' d.sEnd = getSlotD hi d.sEnd ∧
      getSlotD hi' d.sAcc = getSlotD hi d.sAcc ∧
      (∀ s, LebUntouched d s → getSlotD hi' s = getSlotD hi s) := by
  have hpc1 := pc_step_off hwf hcode hpc (off_lt_add hnext (by decide))
  have hpc2 := pc_step_k hwf hcode hpc1 hnext
  obtain ⟨hi1, hs1, hsz1, hg1⟩ := step_addI_all1 hcode hns hhi hmem hvp.shLt hvp.shLt hpc hadd
  obtain ⟨hi2, hs2, hsz2', hg2⟩ := step_cmpI_ult hcode (hsz1.symm ▸ hns) (hsz1 ▸ hhi) hmem
    hvp.tmpLt hvp.shLt hpc1 hcmp
  have hS1 : getSlotD hi1 d.sSh = getSlotD hi d.sSh + 7 := by rw [hg1, lIte_eq]
  refine ⟨hi2, hpc2, .trans hs1 hs2, hsz2'.trans hsz1,
    by rw [hg2, lIte_ne hvp.tmpSh.symm, hS1],
    by rw [hg2, lIte_eq, hS1],
    by rw [hg2, lIte_ne hvp.tmpPtr.symm, hg1, lIte_ne hvp.ptrSh],
    by rw [hg2, lIte_ne hvp.tmpEnd.symm, hg1, lIte_ne hvp.endSh],
    by rw [hg2, lIte_ne hvp.tmpAcc.symm, hg1, lIte_ne hvp.accSh],
    fun s hu => by rw [hg2, lIte_ne hu.2.2.2.2.2, hg1, lIte_ne hu.2.2.1]⟩

/-! ## 2. Block-Level Execution Lemmas (End-Check, Core Body, SLEB128 Tail, Rotated Cont) -/

private theorem exec_ptrEndBranch {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off failOff : Nat} {sPtr sEnd : Slot} {ptrCmpGe : Bool}
    {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size)
    (hend : LebPtrEndSpec fn.entry.toNat slice.size off failOff slice sPtr sEnd ptrCmpGe)
    (hsPtr : sPtr.toNat < fn.numSlots.toNat) (hsEnd : sEnd.toNat < fn.numSlots.toNat)
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size) :
    ∃ pc', pc'.toNat = fn.entry.toNat +
        (if leb128AtEnd ptrCmpGe (getSlotD hi sPtr) (getSlotD hi sEnd) then failOff
         else off + 1) ∧
      LocalSteps P pc hi mem pc' hi mem := by
  obtain ⟨_, tgt, hget, hle, hsub⟩ := hend
  have hpc1 := pc_step_off hwf hcode hpc hnext
  have htgt := tgt_toNat hle hsub
  have hOkP := slotOk_of_lt hns hsPtr; have hOkE := slotOk_of_lt hns hsEnd
  cases ptrCmpGe <;> simp only [Bool.false_eq_true, ↓reduceIte] at hget
  · obtain ⟨hpcLt, hcode'⟩ := code_at_pc hcode hpc hget
    refine ⟨if Frame.get hi sPtr hOkP hhi == Frame.get hi sEnd hOkE hhi then tgt.toUSize
        else pc + 1,
      ?_, .one hpcLt hmem hhi hcode' rfl ⟨hOkP, hOkE⟩ rfl⟩
    rw [← getSlotD_eq hOkP hhi, ← getSlotD_eq hOkE hhi]
    unfold leb128AtEnd; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h : (getSlotD hi sPtr == getSlotD hi sEnd) = true
    · rw [ite_eq_left h, ite_eq_left h]; exact htgt
    · rw [ite_eq_right h, ite_eq_right h]; exact hpc1
  · obtain ⟨hpcLt, hcode'⟩ := code_at_pc hcode hpc hget
    refine ⟨if Frame.get hi sEnd hOkE hhi ≤ Frame.get hi sPtr hOkP hhi then tgt.toUSize
        else pc + 1,
      ?_, .one hpcLt hmem hhi hcode' rfl ⟨hOkP, hOkE⟩ rfl⟩
    rw [← getSlotD_eq hOkP hhi, ← getSlotD_eq hOkE hhi]
    unfold leb128AtEnd; simp only [↓reduceIte, decide_eq_true_eq]
    by_cases h : getSlotD hi sEnd ≤ getSlotD hi sPtr
    · rw [ite_eq_left h, ite_eq_left h]; exact htgt
    · rw [ite_eq_right h, ite_eq_right h]; exact hpc1

private theorem exec_leb128Core {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {off : Nat} {d : Leb128KernelDesc} {pc : USize}
    {hi mem : ByteArray}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size)
    (hvp : LebValProps fn.numSlots.toNat liveIn d)
    (hcore : LebCoreSpec slice off d.sPtr d.sAcc d.sSh d.sByte d.sLo)
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 5 < slice.size)
    (hptrIn : (getSlotD hi d.sPtr).toNat < mem.size) :
    let b := mem[(getSlotD hi d.sPtr).toNat]'hptrIn
    let ptr1 := getSlotD hi d.sPtr + 1
    let acc1 := getSlotD hi d.sAcc ||| ((b.toUInt64 &&& 0x7f) <<< getSlotD hi d.sSh)
    ∃ pc' hi', pc'.toNat = fn.entry.toNat + (off + 5) ∧
      LocalSteps P pc hi mem pc' hi' mem ∧ hi'.size = hi.size ∧
      getSlotD hi' d.sPtr = ptr1 ∧
      getSlotD hi' d.sAcc = acc1 ∧
      getSlotD hi' d.sSh = getSlotD hi d.sSh ∧
      getSlotD hi' d.sEnd = getSlotD hi d.sEnd ∧
      getSlotD hi' d.sByte = b.toUInt64 ∧
      (∀ s, LebUntouched d s → getSlotD hi' s = getSlotD hi s) := by
  obtain ⟨h0, h1, h2, h3, h4or⟩ := hcore
  have hpc1 := pc_step_off hwf hcode hpc (off_lt_add hnext (by decide))
  have hpc2 := pc_step_k hwf hcode hpc1 (off_lt_add hnext (by decide))
  have hpc3 := pc_step_k hwf hcode hpc2 (off_lt_add hnext (by decide))
  have hpc4 := pc_step_k hwf hcode hpc3 (off_lt_add hnext (by decide))
  have hpc5 := pc_step_k hwf hcode hpc4 hnext
  obtain ⟨hi1, hs0, hsz1, hg1⟩ := step_ld1_ff hcode hns hhi hmem hvp.byteLt hvp.ptrLt hpc h0 hptrIn
  obtain ⟨hi2, hs1, hsz2', hg2⟩ :=
    step_addI_all1 hcode (hsz1.symm ▸ hns) (hsz1 ▸ hhi) hmem hvp.ptrLt hvp.ptrLt hpc1 h1
  have hsz2 : hi2.size = hi.size := hsz2'.trans hsz1
  obtain ⟨hi3, hs2, hsz3', hg3⟩ :=
    step_andI hcode (hsz2.symm ▸ hns) (hsz2 ▸ hhi) hmem hvp.loLt hvp.byteLt hpc2 h2
  have hsz3 : hi3.size = hi.size := hsz3'.trans hsz2
  obtain ⟨hi4, hs3, hsz4', hg4⟩ :=
    step_shlM_u64 hcode (hsz3.symm ▸ hns) (hsz3 ▸ hhi) hmem hvp.loLt hvp.loLt hvp.shLt hpc3 h3
  have hsz4 : hi4.size = hi.size := hsz4'.trans hsz3
  obtain ⟨hi5, hs4, hsz5', hg5⟩ :=
    step_or_comm hcode (hsz4.symm ▸ hns) (hsz4 ▸ hhi) hmem hvp.accLt hvp.accLt hvp.loLt hpc4 h4or
  have hp1 : getSlotD hi1 d.sPtr = getSlotD hi d.sPtr := by rw [hg1, lIte_ne hvp.bytePtr.symm]
  have hb2 : getSlotD hi2 d.sByte = (mem[(getSlotD hi d.sPtr).toNat]'hptrIn).toUInt64 := by
    rw [hg2, lIte_ne hvp.bytePtr, hg1, lIte_eq]
  have hs3Eq : getSlotD hi3 d.sSh = getSlotD hi d.sSh := by
    rw [hg3, lIte_ne hvp.loSh.symm, hg2, lIte_ne hvp.ptrSh.symm, hg1, lIte_ne hvp.byteSh.symm]
  have ha4 : getSlotD hi4 d.sAcc = getSlotD hi d.sAcc := by
    rw [hg4, lIte_ne hvp.loAcc.symm, hg3, lIte_ne hvp.loAcc.symm,
      hg2, lIte_ne hvp.ptrAcc.symm, hg1, lIte_ne hvp.byteAcc.symm]
  refine ⟨pc + 1 + 1 + 1 + 1 + 1, hi5, hpc5,
    .trans hs0 (.trans hs1 (.trans hs2 (.trans hs3 hs4))), hsz5'.trans hsz4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg5, lIte_ne hvp.ptrAcc, hg4, lIte_ne hvp.loPtr.symm, hg3, lIte_ne hvp.loPtr.symm,
      hg2, lIte_eq, hp1]
  · rw [hg5, lIte_eq, ha4, hg4, lIte_eq, hg3, lIte_eq, hb2, hs3Eq]
  · rw [hg5, lIte_ne hvp.accSh.symm, hg4, lIte_ne hvp.loSh.symm, hs3Eq]
  · rw [hg5, lIte_ne hvp.endAcc, hg4, lIte_ne hvp.loEnd.symm, hg3, lIte_ne hvp.loEnd.symm,
      hg2, lIte_ne hvp.ptrEnd.symm, hg1, lIte_ne hvp.byteEnd.symm]
  · rw [hg5, lIte_ne hvp.byteAcc, hg4, lIte_ne hvp.loByte.symm, hg3, lIte_ne hvp.loByte.symm, hb2]
  · intro s ⟨h1, h2, _, h4, h5, _⟩
    rw [hg5, lIte_ne h2, hg4, lIte_ne h5, hg3, lIte_ne h5, hg2, lIte_ne h1, hg1, lIte_ne h4]

private theorem exec_sleb128Tail {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {loopDoneOff doneOff : Nat} {d : Leb128KernelDesc}
    {pc : USize} {hi mem : ByteArray} {b : UInt8}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hvp : LebValProps fn.numSlots.toNat liveIn d)
    (htail : LebSlebTailSpec fn.entry.toNat slice loopDoneOff doneOff d.sAcc d.sSh d.sByte
      d.sLo d.sTmp)
    (hpc : pc.toNat = fn.entry.toNat + loopDoneOff)
    (hbyte : getSlotD hi d.sByte = b.toUInt64) :
    let r0 : Leb128Result :=
      { exit := .done, ptr := getSlotD hi d.sPtr, acc := getSlotD hi d.sAcc,
        sh := getSlotD hi d.sSh, lastByte := b }
    let r1 := applySleb128SignExt r0
    ∃ pc' hi', pc'.toNat = fn.entry.toNat + doneOff ∧
      LocalSteps P pc hi mem pc' hi' mem ∧ hi'.size = hi.size ∧
      getSlotD hi' d.sPtr = r1.ptr ∧
      getSlotD hi' d.sAcc = r1.acc ∧
      getSlotD hi' d.sSh = r1.sh ∧
      (∀ s, LebUntouched d s → getSlotD hi' s = getSlotD hi s) := by
  obtain ⟨rfl, hdoneLt, ⟨tgt0, h0, hle0, hsub0⟩, h1, h2, ⟨tgt1, h3, hle1, hsub1⟩, h4, h5, h6or⟩ :=
    htail
  have hs0Raw := step_jntst_u8 (mask := 0x40) hcode hns hhi hmem hvp.byteLt hpc h0 hbyte
  dsimp only [applySleb128SignExt, withSlebExt]
  by_cases hb40 : ((b &&& 0x40) == 0) = true
  · rw [ite_eq_left hb40] at hs0Raw ⊢
    exact ⟨tgt0.toUSize, hi, tgt_toNat hle0 hsub0, hs0Raw, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · rw [ite_eq_right hb40] at hs0Raw ⊢
    have hpc1 := pc_step_off hwf hcode hpc (off_lt_add hdoneLt (by decide))
    obtain ⟨hi2, hpc3, hs12, hsz2, hS2, hT2, hP2, _, hA2, hU2⟩ :=
      exec_addSh_cmp hwf hcode hns hhi hmem hvp h1 h2 hpc1
        (by rw [Nat.add_assoc]; exact off_lt_add hdoneLt (by decide))
    have hhi2 : hi2.size < USize.size := hsz2 ▸ hhi
    have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := hsz2.symm ▸ hns
    have hpc3' : (pc + 1 + 1 + 1).toNat = fn.entry.toNat + (loopDoneOff + 3) := by
      rw [Nat.add_assoc] at hpc3; exact hpc3
    have hs3Raw := step_jeqI_bool hcode hns2 hhi2 hmem hvp.tmpLt hpc3' h3 hT2
    by_cases hlt64 : getSlotD hi d.sSh + 7 < 64
    · rw [ite_eq_left hlt64] at hs3Raw ⊢
      have hpc4 := pc_step_k hwf hcode hpc3' (off_lt_add hdoneLt (by decide))
      have hpc5 := pc_step_k hwf hcode hpc4 (off_lt_add hdoneLt (by decide))
      have hpc6 := pc_step_k hwf hcode hpc5 (off_lt_add hdoneLt (by decide))
      have hpc7 := pc_step_k hwf hcode hpc6 hdoneLt
      obtain ⟨hi3, hs4, hsz3', hg3⟩ := step_movI hcode hns2 hhi2 hmem hvp.loLt hpc4 h4
      have hsz3 : hi3.size = hi.size := hsz3'.trans hsz2
      obtain ⟨hi4, hs5, hsz4', hg4⟩ :=
        step_shlM_u64 hcode (hsz3.symm ▸ hns) (hsz3 ▸ hhi) hmem hvp.loLt hvp.loLt hvp.shLt hpc5 h5
      have hsz4 : hi4.size = hi.size := hsz4'.trans hsz3
      obtain ⟨hi5, hs6, hsz5', hg5⟩ := step_or_comm hcode (hsz4.symm ▸ hns) (hsz4 ▸ hhi) hmem
        hvp.accLt hvp.accLt hvp.loLt hpc6 h6or
      have hS3 : getSlotD hi3 d.sSh = getSlotD hi d.sSh + 7 := by
        rw [hg3, lIte_ne hvp.loSh.symm, hS2]
      refine ⟨pc + 1 + 1 + 1 + 1 + 1 + 1 + 1, hi5, hpc7,
        .trans hs0Raw (.trans hs12 (.trans hs3Raw (.trans hs4 (.trans hs5 hs6)))),
        hsz5'.trans hsz4, ?_, ?_, ?_, ?_⟩
      · rw [hg5, lIte_ne hvp.ptrAcc, hg4, lIte_ne hvp.loPtr.symm, hg3, lIte_ne hvp.loPtr.symm, hP2]
      · rw [hg5, lIte_eq, hg4, lIte_ne hvp.loAcc.symm, hg3, lIte_ne hvp.loAcc.symm, hA2,
          hg4, lIte_eq, hg3, lIte_eq, hS3]
      · rw [hg5, lIte_ne hvp.accSh.symm, hg4, lIte_ne hvp.loSh.symm, hS3]
      · intro s hu
        rw [hg5, lIte_ne hu.2.1, hg4, lIte_ne hu.2.2.2.2.1, hg3, lIte_ne hu.2.2.2.2.1, hU2 s hu]
    · rw [ite_eq_right hlt64] at hs3Raw ⊢
      exact ⟨tgt1.toUSize, hi2, tgt_toNat hle1 hsub1,
        .trans hs0Raw (.trans hs12 hs3Raw), hsz2, hP2, hA2, hS2, hU2⟩

/-- Shared execution of rotated LEB128 continuation (`jtst` at `hdr+5` + `addI; cmpI; jeqI` at
`contOff..contOff+2`), eliminating duplication between `rot_cont_sound` and
`matchLeb128LoopAt_exec`. -/
private theorem exec_rot_byte_and_cont {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {d : Leb128KernelDesc} {loopDoneOff : Nat}
    {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hvp : LebValProps fn.numSlots.toNat liveIn d)
    (hrs : LebRotSpec fn.entry.toNat slice d loopDoneOff)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hptrIn : (getSlotD hi d.sPtr).toNat < mem.size) :
    let b := mem[(getSlotD hi d.sPtr).toNat]'hptrIn
    let ptr1 := getSlotD hi d.sPtr + 1
    let acc1 := getSlotD hi d.sAcc ||| ((b.toUInt64 &&& 0x7f) <<< getSlotD hi d.sSh)
    let sh1 := getSlotD hi d.sSh + 7
    if (b &&& 0x80) == 0 then
      ∃ pcD hiD, pcD.toNat = fn.entry.toNat + loopDoneOff ∧
        LocalSteps P pc hi mem pcD hiD mem ∧ hiD.size = hi.size ∧
        getSlotD hiD d.sPtr = ptr1 ∧ getSlotD hiD d.sAcc = acc1 ∧
        getSlotD hiD d.sSh = getSlotD hi d.sSh ∧ getSlotD hiD d.sByte = b.toUInt64 ∧
        (∀ s, LebUntouched d s → getSlotD hiD s = getSlotD hi s)
    else if sh1 < d.maxShift then
      ∃ pcC hiC, pcC.toNat = fn.entry.toNat + (d.contOff + 3) ∧
        LocalSteps P pc hi mem pcC hiC mem ∧ hiC.size = hi.size ∧
        getSlotD hiC d.sPtr = ptr1 ∧ getSlotD hiC d.sEnd = getSlotD hi d.sEnd ∧
        getSlotD hiC d.sAcc = acc1 ∧ getSlotD hiC d.sSh = sh1 ∧
        (∀ s, LebUntouched d s → getSlotD hiC s = getSlotD hi s)
    else
      ∃ pcF hiF, pcF.toNat = fn.entry.toNat + d.failOff ∧
        LocalSteps P pc hi mem pcF hiF mem ∧ hiF.size = hi.size ∧
        getSlotD hiF d.sPtr = ptr1 ∧ getSlotD hiF d.sAcc = acc1 ∧ getSlotD hiF d.sSh = sh1 ∧
        (∀ s, LebUntouched d s → getSlotD hiF s = getSlotD hi s) := by
  have hldrLt : d.headerOff + 6 < slice.size := hrs.loopDoneEq ▸ hrs.loopDoneLt
  obtain ⟨pc5, hi5, hpc5, hsCore, hsz5, hP5, hA5, hS5, hE5, hB5, hU5⟩ :=
    exec_leb128Core hwf hcode hns hhi hmem hvp hrs.core hpc (off_lt_add hldrLt (by decide)) hptrIn
  have hhi5 : hi5.size < USize.size := hsz5 ▸ hhi
  have hns5 : fn.numSlots.toNat * 8 ≤ hi5.size := hsz5.symm ▸ hns
  obtain ⟨contPc, hjt, hcle, hcsub⟩ := hrs.jtst
  have hs5Raw := step_jtst_u8 (mask := 0x80) hcode hns5 hhi5 hmem hvp.byteLt hpc5 hjt hB5
  dsimp only
  by_cases hb80 : (((mem[(getSlotD hi d.sPtr).toNat]'hptrIn) &&& 0x80) == 0) = true
  · rw [ite_eq_left hb80] at hs5Raw ⊢
    have hpc6 := hrs.loopDoneEq.symm ▸ pc_step_off hwf hcode hpc5 hldrLt
    exact ⟨pc5 + 1, hi5, hpc6, .trans hsCore hs5Raw, hsz5, hP5, hA5, hS5, hB5, hU5⟩
  · rw [ite_eq_right hb80] at hs5Raw ⊢
    obtain ⟨hi7, hpcC2, hsC01, hsz7', hS7, hT7, hP7, hE7, hA7, hU7⟩ :=
      exec_addSh_cmp hwf hcode hns5 hhi5 hmem hvp hrs.addSh hrs.cmpSh
        (tgt_toNat hcle hcsub) (off_lt_add hrs.contEndLt (by decide))
    have hsz7 : hi7.size = hi.size := hsz7'.trans hsz5
    obtain ⟨failPc0, hjeqF, hfle, hfsub⟩ := hrs.jeqFail
    have hsC2Raw := step_jeqI_bool hcode (hsz7.symm ▸ hns) (hsz7 ▸ hhi) hmem hvp.tmpLt hpcC2
      hjeqF hT7
    rw [hS5] at hS7 hT7 hsC2Raw; rw [hP5] at hP7; rw [hE5] at hE7; rw [hA5] at hA7
    have hU7' : ∀ s, LebUntouched d s → getSlotD hi7 s = getSlotD hi s :=
      fun s hu => (hU7 s hu).trans (hU5 s hu)
    have hpre := LocalSteps.trans hsCore (.trans hs5Raw hsC01)
    by_cases hltMax : getSlotD hi d.sSh + 7 < d.maxShift
    · rw [ite_eq_left hltMax] at hsC2Raw ⊢
      exact ⟨contPc.toUSize + 1 + 1 + 1, hi7,
        pc_step_k hwf hcode hpcC2 (off_lt_add hrs.contEndLt (by decide)),
        .trans hpre hsC2Raw, hsz7, hP7, hE7, hA7, hS7, hU7'⟩
    · rw [ite_eq_right hltMax] at hsC2Raw ⊢
      exact ⟨failPc0.toUSize, hi7, tgt_toNat hfle hfsub, .trans hpre hsC2Raw, hsz7,
        hP7, hA7, hS7, hU7'⟩

/-! ## 3. Loop Soundness (Unrotated & Rotated) -/

private theorem lScanLeb128Cont_zero {mem : ByteArray} {ptr endPtr acc sh maxShift : UInt64}
    {ptrCmpGe : Bool} {r : Leb128Result}
    (h : scanLeb128Cont mem ptr endPtr acc sh maxShift ptrCmpGe 0 = some r) : False := by
  unfold scanLeb128Cont at h
  by_cases hsz : mem.size < USize.size ∧ 0 < USize.size
  · rw [dite_eq_left hsz] at h; unfold scanLeb128ContUSize at h
    have hz : USize.ofNat 0 = 0 := USize.toNat_inj.mp (by rw [USize.toNat_ofNat']; simp)
    rw [hz, dite_eq_left (beq_self_eq_true _)] at h; cases h
  · rw [dite_eq_right hsz] at h; unfold scanLeb128ContLarge at h; cases h

private theorem unrot_cont_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {d : Leb128KernelDesc} {loopDoneOff : Nat}
    {mem : ByteArray} (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hmem : mem.size < USize.size) (hvp : LebValProps fn.numSlots.toNat liveIn d)
    (hus : LebUnrotSpec fn.entry.toNat slice d loopDoneOff) :
    ∀ (rem : Nat) (pc : USize) (hi : ByteArray) (r : Leb128Result),
      fn.numSlots.toNat * 8 ≤ hi.size → hi.size < USize.size →
      pc.toNat = fn.entry.toNat + d.headerOff →
      scanLeb128Cont mem (getSlotD hi d.sPtr) (getSlotD hi d.sEnd)
        (getSlotD hi d.sAcc) (getSlotD hi d.sSh) d.maxShift d.ptrCmpGe rem = some r →
      ∃ pcEnd hiEnd,
        pcEnd.toNat = fn.entry.toNat +
          (match r.exit with | .done => loopDoneOff | .fail => d.failOff) ∧
        LocalSteps P pc hi mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
        getSlotD hiEnd d.sPtr = r.ptr ∧
        getSlotD hiEnd d.sAcc = r.acc ∧
        getSlotD hiEnd d.sSh = r.sh ∧
        (r.exit = .done → getSlotD hiEnd d.sByte = r.lastByte.toUInt64) ∧
        (∀ s, LebUntouched d s → getSlotD hiEnd s = getSlotD hi s) := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; exact False.elim (lScanLeb128Cont_zero h)
  | succ rem' ih =>
    intro pc hi r hns hhi hpc hscan
    rw [scanLeb128Cont_succ] at hscan
    obtain ⟨pc1, hpc1, hs0⟩ := exec_ptrEndBranch hwf hcode hns hhi hmem hus.endBr
      hvp.ptrLt hvp.endLt hpc (off_lt_add hus.hdrEndLt (by decide))
    by_cases hend : leb128AtEnd d.ptrCmpGe (getSlotD hi d.sPtr) (getSlotD hi d.sEnd) = true
    · rw [ite_eq_left hend] at hscan hpc1; cases Option.some.inj hscan
      exact ⟨pc1, hi, hpc1, hs0, rfl, rfl, rfl, rfl, (fun h => by cases h), fun _ _ => rfl⟩
    · rw [ite_eq_right hend] at hscan hpc1
      refine some_dite_elim hscan fun hptrIn hscan => ?_
      obtain ⟨pc6, hi6, hpc6, hsCore, hsz6, hP6, hA6, hS6, hE6, hB6, hU6⟩ :=
        exec_leb128Core hwf hcode hns hhi hmem hvp hus.core hpc1
          (by rw [Nat.add_assoc]; exact off_lt_add hus.hdrEndLt (by decide)) hptrIn
      have hhi6 : hi6.size < USize.size := hsz6 ▸ hhi
      have hns6 : fn.numSlots.toNat * 8 ≤ hi6.size := hsz6.symm ▸ hns
      obtain ⟨donePc, hjn, hdle, hdsub⟩ := hus.jntst
      have hpc6' : pc6.toNat = fn.entry.toNat + (d.headerOff + 6) := by
        rw [Nat.add_assoc] at hpc6; exact hpc6
      have hs6Raw := step_jntst_u8 (mask := 0x80) hcode hns6 hhi6 hmem hvp.byteLt hpc6' hjn hB6
      by_cases hb80 : (((mem[(getSlotD hi d.sPtr).toNat]'hptrIn) &&& 0x80) == 0) = true
      · rw [ite_eq_left hb80] at hscan hs6Raw; cases Option.some.inj hscan
        exact ⟨donePc.toUSize, hi6, tgt_toNat hdle hdsub,
          .trans hs0 (.trans hsCore hs6Raw), hsz6, hP6, hA6, hS6, (fun _ => hB6), hU6⟩
      · rw [ite_eq_right hb80] at hscan hs6Raw
        have hpc7 := pc_step_k hwf hcode hpc6' (off_lt_add hus.hdrEndLt (by decide))
        obtain ⟨hi8, hpc9, hs78, hsz8', hS8, hT8, hP8, hE8, hA8, hU8⟩ :=
          exec_addSh_cmp hwf hcode hns6 hhi6 hmem hvp hus.addSh hus.cmpSh hpc7
            (by rw [Nat.add_assoc]; exact hus.hdrEndLt)
        have hpc9' : (pc6 + 1 + 1 + 1).toNat = fn.entry.toNat + (d.headerOff + 9) := by
          rw [Nat.add_assoc] at hpc9; exact hpc9
        have hsz8 : hi8.size = hi.size := hsz8'.trans hsz6
        have hhi8 : hi8.size < USize.size := hsz8 ▸ hhi
        have hns8 : fn.numSlots.toNat * 8 ≤ hi8.size := hsz8.symm ▸ hns
        obtain ⟨backPc, hjnz, hble, hbsub⟩ := hus.jnzBack
        have hs9Raw := step_jnz_bool hcode hns8 hhi8 hmem hvp.tmpLt hpc9' hjnz hT8
        rw [hS6] at hS8 hT8 hs9Raw; rw [hP6] at hP8; rw [hE6] at hE8; rw [hA6] at hA8
        have hU8' : ∀ s, LebUntouched d s → getSlotD hi8 s = getSlotD hi s :=
          fun s hu => (hU8 s hu).trans (hU6 s hu)
        have hpre := LocalSteps.trans hs0 (.trans hsCore (.trans hs6Raw hs78))
        by_cases hltMax : getSlotD hi d.sSh + 7 < d.maxShift
        · rw [ite_eq_left hltMax] at hscan hs9Raw
          rw [← hP8, ← hE8, ← hA8, ← hS8] at hscan
          obtain ⟨pcEnd, hiEnd, hpcE, hsRest, hszE, hPE, hAE, hSE, hBE, hUE⟩ :=
            ih backPc.toUSize hi8 r hns8 hhi8 (tgt_toNat hble hbsub) hscan
          exact ⟨pcEnd, hiEnd, hpcE, .trans hpre (.trans hs9Raw hsRest),
            hszE.trans hsz8, hPE, hAE, hSE, hBE, fun s hu => (hUE s hu).trans (hU8' s hu)⟩
        · rw [ite_eq_right hltMax] at hscan hs9Raw; cases Option.some.inj hscan
          rcases hus.ovFail with h10 | ⟨ovPc, h10, hovLe, hovSub⟩
          · have hpc10 := pc_step_off hwf hcode hpc9' (h10 ▸ hus.failLt)
            exact ⟨pc6 + 1 + 1 + 1 + 1, hi8, h10.symm ▸ hpc10, .trans hpre hs9Raw, hsz8,
              hP8, hA8, hS8, (fun h => by cases h), hU8'⟩
          · have h10Lt : d.headerOff + 10 < slice.size :=
              Nat.lt_of_not_ge fun hge => by rw [Array.getElem?_eq_none hge] at h10; cases h10
            have hpc10 := pc_step_off hwf hcode hpc9' h10Lt
            obtain ⟨hpc10Lt, hc10⟩ := code_at_pc hcode hpc10 h10
            exact ⟨ovPc.toUSize, hi8, tgt_toNat hovLe hovSub,
              .trans (.trans hpre hs9Raw) (.one hpc10Lt hmem hhi8 hc10 rfl trivial rfl),
              hsz8, hP8, hA8, hS8, (fun h => by cases h), hU8'⟩

private theorem rot_cont_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {d : Leb128KernelDesc} {loopDoneOff : Nat}
    {mem : ByteArray} (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hmem : mem.size < USize.size) (hvp : LebValProps fn.numSlots.toNat liveIn d)
    (hrs : LebRotSpec fn.entry.toNat slice d loopDoneOff) :
    ∀ (rem : Nat) (pc : USize) (hi : ByteArray) (r : Leb128Result),
      fn.numSlots.toNat * 8 ≤ hi.size → hi.size < USize.size →
      pc.toNat = fn.entry.toNat + (d.contOff + 3) →
      scanLeb128Cont mem (getSlotD hi d.sPtr) (getSlotD hi d.sEnd)
        (getSlotD hi d.sAcc) (getSlotD hi d.sSh) d.maxShift d.ptrCmpGe rem = some r →
      ∃ pcEnd hiEnd,
        pcEnd.toNat = fn.entry.toNat +
          (match r.exit with | .done => loopDoneOff | .fail => d.failOff) ∧
        LocalSteps P pc hi mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
        getSlotD hiEnd d.sPtr = r.ptr ∧
        getSlotD hiEnd d.sAcc = r.acc ∧
        getSlotD hiEnd d.sSh = r.sh ∧
        (r.exit = .done → getSlotD hiEnd d.sByte = r.lastByte.toUInt64) ∧
        (∀ s, LebUntouched d s → getSlotD hiEnd s = getSlotD hi s) := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; exact False.elim (lScanLeb128Cont_zero h)
  | succ rem' ih =>
    intro pc hi r hns hhi hpc hscan
    rw [scanLeb128Cont_succ] at hscan
    obtain ⟨pc4, hpc4, hsEnd⟩ := exec_ptrEndBranch hwf hcode hns hhi hmem hrs.endBr
      hvp.ptrLt hvp.endLt hpc hrs.contEndLt
    by_cases hend : leb128AtEnd d.ptrCmpGe (getSlotD hi d.sPtr) (getSlotD hi d.sEnd) = true
    · rw [ite_eq_left hend] at hscan hpc4; cases Option.some.inj hscan
      exact ⟨pc4, hi, hpc4, hsEnd, rfl, rfl, rfl, rfl, (fun h => by cases h), fun _ _ => rfl⟩
    · rw [ite_eq_right hend] at hscan hpc4
      refine some_dite_elim hscan fun hptrIn hscan => ?_
      obtain ⟨backPc, hjmp, hble, hbsub⟩ := hrs.jmpBack
      obtain ⟨hpc4Lt, hcJmp⟩ := code_at_pc hcode hpc4 hjmp
      have hsJmp : LocalSteps P pc4 hi mem backPc.toUSize hi mem :=
        .one hpc4Lt hmem hhi hcJmp rfl trivial rfl
      have hstep := exec_rot_byte_and_cont (pc := backPc.toUSize) hwf hcode hns hhi hmem hvp hrs
        (tgt_toNat hble hbsub) hptrIn
      dsimp only at hstep
      by_cases hb80 : (((mem[(getSlotD hi d.sPtr).toNat]'hptrIn) &&& 0x80) == 0) = true
      · rw [ite_eq_left hb80] at hscan hstep; cases Option.some.inj hscan
        obtain ⟨pcD, hiD, hpcD, hsD, hszD, hPD, hAD, hSD, hBD, hUD⟩ := hstep
        exact ⟨pcD, hiD, hpcD, .trans hsEnd (.trans hsJmp hsD), hszD, hPD, hAD, hSD,
          (fun _ => hBD), hUD⟩
      · rw [ite_eq_right hb80] at hscan hstep
        by_cases hltMax : getSlotD hi d.sSh + 7 < d.maxShift
        · rw [ite_eq_left hltMax] at hscan hstep
          obtain ⟨pcC, hiC, hpcC, hsC, hszC, hPC, hEC, hAC, hSC, hUC⟩ := hstep
          rw [← hPC, ← hEC, ← hAC, ← hSC] at hscan
          obtain ⟨pcE, hiE, hpcE, hsRest, hszE, hPE, hAE, hSE, hBE, hUE⟩ :=
            ih pcC hiC r (hszC.symm ▸ hns) (hszC ▸ hhi) hpcC hscan
          exact ⟨pcE, hiE, hpcE, .trans hsEnd (.trans hsJmp (.trans hsC hsRest)),
            hszE.trans hszC, hPE, hAE, hSE, hBE, fun s hu => (hUE s hu).trans (hUC s hu)⟩
        · rw [ite_eq_right hltMax] at hscan hstep; cases Option.some.inj hscan
          obtain ⟨pcF, hiF, hpcF, hsF, hszF, hPF, hAF, hSF, hUF⟩ := hstep
          exact ⟨pcF, hiF, hpcF, .trans hsEnd (.trans hsJmp hsF), hszF, hPF, hAF, hSF,
            (fun h => by cases h), hUF⟩

/-! ## 4. Prologue, Unpacking & Main Soundness Theorems -/

private theorem exec_leb128ZeroPrologue {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {s1 s2 : Slot} {d0 : Leb128KernelDesc}
    {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hvp : LebValProps fn.numSlots.toNat liveIn d0)
    (h0 : slice[hdr]? = some (.movI s1 0)) (h1 : slice[hdr + 1]? = some (.movI s2 0))
    (hslots : (s1 = d0.sSh ∧ s2 = d0.sAcc) ∨ (s1 = d0.sAcc ∧ s2 = d0.sSh))
    (hnext : hdr + 2 < slice.size) (hpc : pc.toNat = fn.entry.toNat + hdr) :
    ∃ pc0 hi0, pc0.toNat = fn.entry.toNat + (hdr + 2) ∧
      LocalSteps P pc hi mem pc0 hi0 mem ∧ hi0.size = hi.size ∧
      getSlotD hi0 d0.sAcc = 0 ∧ getSlotD hi0 d0.sSh = 0 ∧
      (∀ s, s ≠ d0.sAcc → s ≠ d0.sSh → getSlotD hi0 s = getSlotD hi s) := by
  have hpc1 := pc_step_off hwf hcode hpc (off_lt_add hnext (by decide))
  have hpc2 := pc_step_k hwf hcode hpc1 hnext
  have hs1Lt : s1.toNat < fn.numSlots.toNat := by
    rcases hslots with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hvp.shLt; exact hvp.accLt
  have hs2Lt : s2.toNat < fn.numSlots.toNat := by
    rcases hslots with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hvp.accLt; exact hvp.shLt
  obtain ⟨hi1, hs0, hsz1, hg1⟩ := step_movI hcode hns hhi hmem hs1Lt hpc h0
  obtain ⟨hi2, hs1, hsz2', hg2⟩ :=
    step_movI hcode (hsz1.symm ▸ hns) (hsz1 ▸ hhi) hmem hs2Lt hpc1 h1
  refine ⟨pc + 1 + 1, hi2, hpc2, .trans hs0 hs1, hsz2'.trans hsz1, ?_, ?_, ?_⟩
  · rcases hslots with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hg2, lIte_eq]
    · rw [hg2, lIte_ne hvp.accSh, hg1, lIte_eq]
  · rcases hslots with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hg2, lIte_ne hvp.accSh.symm, hg1, lIte_eq]
    · rw [hg2, lIte_eq]
  · intro s hA hS
    rcases hslots with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hg2, lIte_ne hA, hg1, lIte_ne hS]
    · rw [hg2, lIte_ne hS, hg1, lIte_ne hA]

private theorem execLeb128KernelHi_elim {d : Leb128KernelDesc} {hi mem hi' : ByteArray}
    {exit : Leb128Exit} {hhi : hi.size < USize.size} {R : Prop}
    (hrun : execLeb128KernelHi d hi mem hhi = some (exit, hi'))
    (k : ∀ (_ : mem.size < USize.size)
      (hPtr : Frame.SlotOk hi d.sPtr) (hEnd : Frame.SlotOk hi d.sEnd)
      (hAcc : Frame.SlotOk hi d.sAcc) (hSh : Frame.SlotOk hi d.sSh) (r : Leb128Result),
      (let p := Frame.get hi d.sPtr hPtr hhi
       let e := Frame.get hi d.sEnd hEnd hhi
       let a := if d.zeroInit then 0 else Frame.get hi d.sAcc hAcc hhi
       let s := if d.zeroInit then 0 else Frame.get hi d.sSh hSh hhi
       if d.signExt then scanLeb128I64 mem p e a s d.maxShift d.ptrCmpGe d.isRotated
       else scanLeb128U64 mem p e a s d.maxShift d.ptrCmpGe d.isRotated) = some r →
      exit = r.exit → hi'.size = hi.size →
      (∀ s, getSlotD hi' s =
        if s = d.sSh then r.sh else if s = d.sAcc then r.acc
        else if s = d.sPtr then r.ptr else getSlotD hi s) →
      R) : R := by
  rw [execLeb128KernelHi_eq_spec] at hrun
  refine some_ite_dite4 hrun fun hmem hPtr hEnd hAcc hSh hrun => ?_
  extract_lets p e a s res at hrun
  cases hr : res with
  | none => rw [hr] at hrun; cases hrun
  | some r =>
    rw [hr] at hrun; dsimp only at hrun
    injection hrun with hp; injection hp with hex hhi'Eq
    have hsz3 : hi'.size = hi.size := hhi'Eq ▸
      (Frame.set_size ..).trans ((Frame.set_size ..).trans (Frame.set_size ..))
    refine k hmem hPtr hEnd hAcc hSh r hr hex.symm hsz3 fun s => ?_
    rw [← hhi'Eq]
    exact (getSlotD_set _ _).trans (by
      by_cases h1 : s = d.sSh; · rw [ite_eq_left h1, ite_eq_left h1]
      rw [ite_eq_right h1, ite_eq_right h1]
      exact (getSlotD_set _ _).trans (by
        by_cases h2 : s = d.sAcc; · rw [ite_eq_left h2, ite_eq_left h2]
        rw [ite_eq_right h2, ite_eq_right h2]
        exact getSlotD_set _ _))

private theorem execLeb128KernelHi_unpack {ns : Nat} {liveIn : Array (Array Bool)}
    {d : Leb128KernelDesc} {hi mem hi' : ByteArray}
    {exit : Leb128Exit} {hhi : hi.size < USize.size}
    (hvp : LebValProps ns liveIn d)
    (hrun : execLeb128KernelHi d hi mem hhi = some (exit, hi')) :
    mem.size < USize.size ∧ hi'.size = hi.size ∧
    ∃ r0 r,
      scanLeb128U64 mem (getSlotD hi d.sPtr) (getSlotD hi d.sEnd)
        (if d.zeroInit then 0 else getSlotD hi d.sAcc)
        (if d.zeroInit then 0 else getSlotD hi d.sSh) d.maxShift d.ptrCmpGe d.isRotated = some r0 ∧
      r = (if d.signExt then applySleb128SignExt r0 else r0) ∧
      exit = r.exit ∧
      getSlotD hi' d.sPtr = r.ptr ∧
      getSlotD hi' d.sAcc = r.acc ∧
      getSlotD hi' d.sSh = r.sh ∧
      (∀ s, s ≠ d.sPtr → s ≠ d.sAcc → s ≠ d.sSh → getSlotD hi' s = getSlotD hi s) := by
  refine execLeb128KernelHi_elim hrun fun hmem hPtr hEnd hAcc hSh r hres hex hsz3 hg' => ?_
  dsimp only at hres
  rw [← getSlotD_eq hPtr hhi, ← getSlotD_eq hEnd hhi,
      ← getSlotD_eq hAcc hhi, ← getSlotD_eq hSh hhi] at hres
  have hpair : ∃ r0,
      scanLeb128U64 mem (getSlotD hi d.sPtr) (getSlotD hi d.sEnd)
        (if d.zeroInit then 0 else getSlotD hi d.sAcc)
        (if d.zeroInit then 0 else getSlotD hi d.sSh) d.maxShift d.ptrCmpGe d.isRotated = some r0 ∧
      r = (if d.signExt then applySleb128SignExt r0 else r0) := by
    cases hse : d.signExt with
    | false => rw [hse, ite_eq_right Bool.false_ne_true] at hres; exact ⟨r, hres, rfl⟩
    | true =>
      rw [hse, ite_eq_left rfl] at hres; unfold scanLeb128I64 at hres
      cases h0 : scanLeb128U64 mem (getSlotD hi d.sPtr) (getSlotD hi d.sEnd)
          (if d.zeroInit then 0 else getSlotD hi d.sAcc)
          (if d.zeroInit then 0 else getSlotD hi d.sSh)
          d.maxShift d.ptrCmpGe d.isRotated with
      | none => rw [h0] at hres; cases hres
      | some r0 => rw [h0] at hres; exact ⟨r0, rfl, (Option.some.inj hres).symm⟩
  obtain ⟨r0, hs0, hrEq⟩ := hpair
  exact ⟨hmem, hsz3, r0, r, hs0, hrEq, hex,
    by rw [hg', lIte_ne hvp.ptrSh, lIte_ne hvp.ptrAcc, lIte_eq],
    by rw [hg', lIte_ne hvp.accSh, lIte_eq],
    by rw [hg', lIte_eq],
    fun s h1 h2 h3 => by rw [hg', lIte_ne h3, lIte_ne h2, lIte_ne h1]⟩

private theorem matchLeb128LoopAt_exec {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : Leb128KernelDesc}
    {loopDoneOff : Nat} {pc : USize} {hi mem : ByteArray} {r0 : Leb128Result}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hvp : LebValProps fn.numSlots.toNat liveIn desc)
    (hcases : (desc.isRotated = false ∧ LebUnrotSpec fn.entry.toNat slice desc loopDoneOff) ∨
      (desc.isRotated = true ∧ LebRotSpec fn.entry.toNat slice desc loopDoneOff))
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size)
    (hscan0 : scanLeb128U64 mem (getSlotD hi desc.sPtr) (getSlotD hi desc.sEnd)
      (getSlotD hi desc.sAcc) (getSlotD hi desc.sSh) desc.maxShift desc.ptrCmpGe
      desc.isRotated = some r0) :
    let r := if desc.signExt then applySleb128SignExt r0 else r0
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff r.exit ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
      getSlotD hiEnd desc.sPtr = r.ptr ∧
      getSlotD hiEnd desc.sAcc = r.acc ∧
      getSlotD hiEnd desc.sSh = r.sh ∧
      (∀ s, LebUntouched desc s → getSlotD hiEnd s = getSlotD hi s) := by
  intro r
  have hloop :
      ∃ pcLoop hiLoop,
        pcLoop.toNat = fn.entry.toNat +
          (match r0.exit with | .done => loopDoneOff | .fail => desc.failOff) ∧
        LocalSteps P pc hi mem pcLoop hiLoop mem ∧ hiLoop.size = hi.size ∧
        getSlotD hiLoop desc.sPtr = r0.ptr ∧
        getSlotD hiLoop desc.sAcc = r0.acc ∧
        getSlotD hiLoop desc.sSh = r0.sh ∧
        (r0.exit = .done → getSlotD hiLoop desc.sByte = r0.lastByte.toUInt64) ∧
        (∀ s, LebUntouched desc s → getSlotD hiLoop s = getSlotD hi s) := by
    rw [scanLeb128U64_eq_spec] at hscan0
    refine some_dite_elim hscan0 fun _ hscan0 => ?_
    rcases hcases with ⟨hrotF, hus⟩ | ⟨hrotT, hrs⟩
    · have hcont11 : scanLeb128Cont mem (getSlotD hi desc.sPtr) (getSlotD hi desc.sEnd)
          (getSlotD hi desc.sAcc) (getSlotD hi desc.sSh) desc.maxShift desc.ptrCmpGe 11 =
          some r0 := by
        rw [scanLeb128Cont_succ]; simpa [hrotF] using hscan0
      exact unrot_cont_sound hwf hcode hmem hvp hus 11 pc hi r0 hns hhi hpc hcont11
    · simp only [hrotT, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hscan0
      refine some_dite_elim hscan0 fun hptrIn hscan0 => ?_
      have hstep := exec_rot_byte_and_cont hwf hcode hns hhi hmem hvp hrs hpc hptrIn
      dsimp only at hstep
      by_cases hb80 : (((mem[(getSlotD hi desc.sPtr).toNat]'hptrIn) &&& 0x80) == 0) = true
      · rw [ite_eq_left hb80] at hscan0 hstep; cases Option.some.inj hscan0
        obtain ⟨pcD, hiD, hpcD, hsD, hszD, hPD, hAD, hSD, hBD, hUD⟩ := hstep
        exact ⟨pcD, hiD, hpcD, hsD, hszD, hPD, hAD, hSD, (fun _ => hBD), hUD⟩
      · rw [ite_eq_right hb80] at hscan0 hstep
        by_cases hltMax : getSlotD hi desc.sSh + 7 < desc.maxShift
        · rw [ite_eq_left hltMax] at hscan0 hstep
          obtain ⟨pcC, hiC, hpcC, hsC, hszC, hPC, hEC, hAC, hSC, hUC⟩ := hstep
          rw [← hPC, ← hEC, ← hAC, ← hSC] at hscan0
          obtain ⟨pcE, hiE, hpcE, hsRest, hszE, hPE, hAE, hSE, hBE, hUE⟩ :=
            rot_cont_sound hwf hcode hmem hvp hrs 10 pcC hiC r0
              (hszC.symm ▸ hns) (hszC ▸ hhi) hpcC hscan0
          exact ⟨pcE, hiE, hpcE, .trans hsC hsRest, hszE.trans hszC, hPE, hAE, hSE, hBE,
            fun s hu => (hUE s hu).trans (hUC s hu)⟩
        · rw [ite_eq_right hltMax] at hscan0 hstep; cases Option.some.inj hscan0
          obtain ⟨pcF, hiF, hpcF, hsF, hszF, hPF, hAF, hSF, hUF⟩ := hstep
          exact ⟨pcF, hiF, hpcF, hsF, hszF, hPF, hAF, hSF, (fun h => by cases h), hUF⟩
  obtain ⟨pcLoop, hiLoop, hpcLoop, hsLoop, hszLoop, hPL, hAL, hSL, hBL, hUL⟩ := hloop
  have htailOk : (desc.signExt = false ∧ desc.doneOff = loopDoneOff) ∨
      (desc.signExt = true ∧
        LebSlebTailSpec fn.entry.toNat slice loopDoneOff desc.doneOff desc.sAcc desc.sSh
          desc.sByte desc.sLo desc.sTmp) := by
    rcases hcases with ⟨_, hus⟩ | ⟨_, hrs⟩; exact hus.tailOk; exact hrs.tailOk
  rcases htailOk with ⟨hseF, hdEq⟩ | ⟨hseT, htail⟩
  · have hrEq' : r = r0 := by dsimp only [r]; rw [hseF]; rfl
    rw [hrEq']
    refine ⟨pcLoop, hiLoop, ?_, hsLoop, hszLoop, hPL, hAL, hSL, hUL⟩
    cases hre : r0.exit <;> rw [hre] at hpcLoop
    · dsimp only [Leb128KernelDesc.exitOff]; rw [hdEq]; exact hpcLoop
    · exact hpcLoop
  · have hrEq' : r = applySleb128SignExt r0 := by dsimp only [r]; rw [hseT]; rfl
    rw [hrEq']
    cases hre : r0.exit with
    | fail =>
      have happF : applySleb128SignExt r0 = r0 := by
        unfold applySleb128SignExt withSlebExt; cases r0; simp only at hre; subst hre; rfl
      rw [happF]; rw [hre] at hpcLoop ⊢
      exact ⟨pcLoop, hiLoop, hpcLoop, hsLoop, hszLoop, hPL, hAL, hSL, hUL⟩
    | done =>
      rw [hre] at hpcLoop; dsimp only at hpcLoop
      obtain ⟨pcEnd, hiEnd, hpcE, hsTail, hszE, hPE, hAE, hSE, hUE⟩ :=
        exec_sleb128Tail hwf hcode (hszLoop.symm ▸ hns) (hszLoop ▸ hhi) hmem hvp htail
          hpcLoop (hBL hre)
      have happlyEq :
          applySleb128SignExt (Leb128Result.mk .done (getSlotD hiLoop desc.sPtr)
            (getSlotD hiLoop desc.sAcc) (getSlotD hiLoop desc.sSh) r0.lastByte) =
          applySleb128SignExt r0 := by
        rw [hPL, hAL, hSL]; cases r0; simp only at hre; subst hre; rfl
      have hexDone : (applySleb128SignExt r0).exit = .done := by
        unfold applySleb128SignExt withSlebExt; rw [hre]; dsimp only
        by_cases h1 : ((r0.lastByte &&& 0x40) == 0) = true
        · rw [ite_eq_left h1]
        · rw [ite_eq_right h1]; by_cases h2 : r0.sh + 7 < 64
          · rw [ite_eq_left h2]
          · rw [ite_eq_right h2]
      rw [happlyEq] at hPE hAE hSE
      exact ⟨pcEnd, hiEnd, by rw [hexDone]; exact hpcE, .trans hsLoop hsTail,
        hszE.trans hszLoop, hPE, hAE, hSE, fun s hu => (hUE s hu).trans (hUL s hu)⟩

private theorem mkLebFrameLiveAgree {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : Leb128KernelDesc} {hi hi' hiEnd : ByteArray} {r : Leb128Result} {ex : Leb128Exit}
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hvp : LebValProps fn.numSlots.toNat liveIn desc)
    (hhi'Sz : hi'.size = hi.size) (hESz : hiEnd.size = hi.size)
    (hP' : getSlotD hi' desc.sPtr = r.ptr) (hA' : getSlotD hi' desc.sAcc = r.acc)
    (hS' : getSlotD hi' desc.sSh = r.sh)
    (hO' : ∀ s, s ≠ desc.sPtr → s ≠ desc.sAcc → s ≠ desc.sSh → getSlotD hi' s = getSlotD hi s)
    (hPE : getSlotD hiEnd desc.sPtr = r.ptr) (hAE : getSlotD hiEnd desc.sAcc = r.acc)
    (hSE : getSlotD hiEnd desc.sSh = r.sh)
    (hUE : ∀ s, LebUntouched desc s → getSlotD hiEnd s = getSlotD hi s) :
    FrameLiveAgree fn.numSlots (liveIn.getD (desc.exitOff ex) #[]) hiEnd hi' := by
  have hrow : (liveIn.getD (desc.exitOff ex) #[]).size = fn.numSlots.toNat ∧
      (liveIn.getD (desc.exitOff ex) #[]).getD desc.sByte.toNat false = false ∧
      (liveIn.getD (desc.exitOff ex) #[]).getD desc.sLo.toNat false = false ∧
      (liveIn.getD (desc.exitOff ex) #[]).getD desc.sTmp.toNat false = false := by
    cases ex with
    | done => exact ⟨hvp.doneSz, hvp.doneDeadB, hvp.doneDeadL, hvp.doneDeadT⟩
    | fail => exact ⟨hvp.failSz, hvp.failDeadB, hvp.failDeadL, hvp.failDeadT⟩
  refine ⟨hrow.1, hESz.symm ▸ hns, hESz.symm ▸ hhi, hhi'Sz.symm ▸ hns, hhi'Sz.symm ▸ hhi,
    fun s _ hlv ha hb hza hzb => ?_⟩
  rw [← getSlotD_eq ha hza, ← getSlotD_eq hb hzb]
  by_cases h1 : s = desc.sPtr; · subst h1; rw [hP', hPE]
  by_cases h2 : s = desc.sAcc; · subst h2; rw [hA', hAE]
  by_cases h3 : s = desc.sSh; · subst h3; rw [hS', hSE]
  have h4 : s ≠ desc.sByte := fun h => by subst h; rw [hrow.2.1] at hlv; cases hlv
  have h5 : s ≠ desc.sLo := fun h => by subst h; rw [hrow.2.2.1] at hlv; cases hlv
  have h6 : s ≠ desc.sTmp := fun h => by subst h; rw [hrow.2.2.2] at hlv; cases hlv
  rw [hO' s h1 h2 h3, hUE s ⟨h1, h2, h3, h4, h5, h6⟩]

private theorem checkLeb128KernelAt_localSteps_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : Leb128KernelDesc}
    {pc : USize} {hi mem hi' : ByteArray} {exit : Leb128Exit} {hhi : hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkLeb128KernelAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hrun : execLeb128KernelHi desc hi mem hhi = some (exit, hi')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff exit ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.exitOff exit) #[]) hiEnd hi' ∧
      hiEnd.size = hi.size ∧ hi'.size = hi.size := by
  have hcode := extractSlice_code_props hbound hslice
  generalize hhdr : desc.headerOff = hdr at hchk hpc
  rcases checkLeb128KernelAt_unpack hchk with
    ⟨s1, s2, d0, loopDoneOff, rfl, _, hd0Hdr, h0, h1, hslots, hvp0, hcases0⟩ |
    ⟨loopDoneOff, hziF, _, hvp, hcases⟩
  · have hvpZ : LebValProps fn.numSlots.toNat liveIn
        { d0 with zeroInit := true, headerOff := hdr } := by
      cases d0; cases hvp0; constructor <;> assumption
    obtain ⟨hmem, hhi'Sz, r0, r, hscan0, hrEq, hexEq, hP', hA', hS', hO'⟩ :=
      execLeb128KernelHi_unpack hvpZ hrun
    dsimp only at hscan0 hrEq hexEq hP' hA' hS' hO'
    simp only [↓reduceIte] at hscan0
    have hhdr2Lt : hdr + 2 < slice.size := by
      rcases hcases0 with ⟨_, hus⟩ | ⟨_, hrs⟩
      · exact Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) (hd0Hdr ▸ hus.hdrEndLt)
      · exact Nat.lt_trans (Nat.lt_add_of_pos_right (by decide))
          (hd0Hdr ▸ hrs.loopDoneEq ▸ hrs.loopDoneLt)
    obtain ⟨pc0, hi0, hpc0, hsPro, hsz0, hA0, hS0, hO0⟩ :=
      exec_leb128ZeroPrologue hwf hcode hns hhi hmem hvp0 h0 h1 hslots hhdr2Lt hpc
    have hscan0' : scanLeb128U64 mem (getSlotD hi0 d0.sPtr) (getSlotD hi0 d0.sEnd)
        (getSlotD hi0 d0.sAcc) (getSlotD hi0 d0.sSh) d0.maxShift d0.ptrCmpGe d0.isRotated =
        some r0 := by
      rw [hO0 d0.sPtr hvp0.ptrAcc hvp0.ptrSh, hO0 d0.sEnd hvp0.endAcc hvp0.endSh, hA0, hS0]
      exact hscan0
    obtain ⟨pcEnd, hiEnd, hpcEnd, hsBody, hszE, hPE, hAE, hSE, hUE⟩ :=
      matchLeb128LoopAt_exec hwf hcode hvp0 hcases0 (hd0Hdr ▸ hpc0)
        (hsz0.symm ▸ hns) (hsz0 ▸ hhi) hmem hscan0'
    rw [← hrEq] at hpcEnd hPE hAE hSE
    subst exit
    refine ⟨pcEnd, hiEnd, hpcEnd, .trans hsPro hsBody,
      mkLebFrameLiveAgree hns hhi hvpZ hhi'Sz (hszE.trans hsz0) hP' hA' hS' hO' hPE hAE hSE
        (fun s hu => (hUE s hu).trans (hO0 s hu.2.1 hu.2.2.1)),
      hszE.trans hsz0, hhi'Sz⟩
  · obtain ⟨hmem, hhi'Sz, r0, r, hscan0, hrEq, hexEq, hP', hA', hS', hO'⟩ :=
      execLeb128KernelHi_unpack hvp hrun
    simp only [hziF, Bool.false_eq_true, ↓reduceIte] at hscan0
    obtain ⟨pcEnd, hiEnd, hpcEnd, hsBody, hszE, hPE, hAE, hSE, hUE⟩ :=
      matchLeb128LoopAt_exec hwf hcode hvp hcases (hhdr ▸ hpc) hns hhi hmem hscan0
    rw [← hrEq] at hpcEnd hPE hAE hSE
    subst exit
    exact ⟨pcEnd, hiEnd, hpcEnd, hsBody,
      mkLebFrameLiveAgree hns hhi hvp hhi'Sz hszE hP' hA' hS' hO' hPE hAE hSE hUE, hszE, hhi'Sz⟩

/-- Main Wave-2 soundness theorem for `Leb128Kernel` directly against `BankCfg` /
`PackedStepRel`. -/
public theorem checkLeb128KernelAt_packedStepRel_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : Leb128KernelDesc}
    {c : BankCfg} {hi' : ByteArray} {exit : Leb128Exit} {hhi : c.hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkLeb128KernelAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : c.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ c.hi.size) (hbank : CallBankOk c.bank)
    (hrun : execLeb128KernelHi desc c.hi c.mem hhi = some (exit, hi')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff exit ∧
      PackedStepRel P c (.next pcEnd hiEnd c.mem c.bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.exitOff exit) #[]) hiEnd hi' ∧
      hiEnd.size = c.hi.size ∧ hi'.size = c.hi.size := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hloc, hag, hESz, hhi'Sz⟩ :=
    checkLeb128KernelAt_localSteps_sound hwf hbound hslice hchk hpc hns hrun
  exact ⟨pcEnd, hiEnd, hpcEnd, hloc.toPackedStepRel hbank, hag, hESz, hhi'Sz⟩

/-- Direct multi-step `VM.stepSafe` soundness theorem for `Leb128Kernel`. -/
public theorem checkLeb128KernelAt_vmStepSafe_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : Leb128KernelDesc}
    {s : VM.State} {hi' : ByteArray} {exit : Leb128Exit} {hhi : s.hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkLeb128KernelAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : s.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ s.hi.size)
    (hrun : execLeb128KernelHi desc s.hi s.mem hhi = some (exit, hi')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff exit ∧
      VMSafeSteps P s ⟨pcEnd, hiEnd, s.mem, s.stk, s.retCount⟩ ∧
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.exitOff exit) #[]) hiEnd hi' ∧
      hiEnd.size = s.hi.size ∧ hi'.size = s.hi.size := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hloc, hag, hESz, hhi'Sz⟩ :=
    checkLeb128KernelAt_localSteps_sound hwf hbound hslice hchk hpc hns hrun
  exact ⟨pcEnd, hiEnd, hpcEnd, hloc.toVMSafeSteps s.stk s.retCount, hag, hESz, hhi'Sz⟩

private theorem leb128Desc_eq_of_beq {a b : Leb128KernelDesc} (h : (a == b) = true) : a = b := by
  cases a; cases b
  unfold BEq.beq at h
  dsimp only [instBEqLeb128KernelDesc, instBEqLeb128KernelDesc.beq] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- Side-table validator soundness (matching `checkMemSideTable_sound`). -/
public theorem checkLeb128SideTable_sound {P : Prog} {entries : Array (Nat × Leb128KernelDesc)}
    (hchk : checkLeb128SideTable P entries = true) {i fnIdx : Nat} {desc : Leb128KernelDesc}
    (hget : entries[i]? = some (fnIdx, desc)) :
    ∃ fn, P.fns[fnIdx]? = some fn ∧
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn = true ∧
      checkLeb128KernelAt P.fns fn slice liveIn desc.headerOff = some desc ∧
      leb128DescSlotsLive (liveIn.getD desc.headerOff #[]) desc = true :=
  checkKernelSideTable_sound_of leb128Desc_eq_of_beq
    (fun fn slice liveIn d => checkLeb128KernelAt P.fns fn slice liveIn d.headerOff)
    (fun _ _ liveIn d => leb128DescSlotsLive (liveIn.getD d.headerOff #[]) d) hchk hget

/-- Slot-bounds and pairwise-distinctness predicate for `Leb128KernelDesc`. -/
public def Leb128DescSlotsOk (ns : Nat) (d : Leb128KernelDesc) : Prop :=
  d.sPtr.toNat < ns ∧ d.sEnd.toNat < ns ∧ d.sAcc.toNat < ns ∧ d.sSh.toNat < ns ∧
  d.sPtr ≠ d.sAcc ∧ d.sPtr ≠ d.sSh ∧ d.sAcc ≠ d.sSh

/-- Flat-`ByteArray` `execLeb128KernelHi` refines `execLeb128KernelFrame` under dirty
`FrameLiveRel` (matching `execMemKernelHi_refines_frame`). -/
public theorem execLeb128KernelHi_refines_frame {ns : UInt16} {hdrRow exitRow : Array Bool}
    {desc : Leb128KernelDesc} {af : List UInt64} {hi mem hi' : ByteArray} {exit : Leb128Exit}
    (hhi : hi.size < USize.size) (hrel : FrameLiveRel ns hdrRow af hi)
    (hok : Leb128DescSlotsOk ns.toNat desc) (hlive : leb128DescSlotsLive hdrRow desc = true)
    (hexitSz : exitRow.size = ns.toNat)
    (hprop : ∀ u, u < ns.toNat → exitRow.getD u false = true →
      u ≠ desc.sPtr.toNat → u ≠ desc.sAcc.toNat → u ≠ desc.sSh.toNat →
      hdrRow.getD u false = true)
    (hrun : execLeb128KernelHi desc hi mem hhi = some (exit, hi')) :
    ∃ f', execLeb128KernelFrame desc af mem = some (exit, f') ∧
      hi'.size = hi.size ∧ FrameLiveRel ns exitRow f' hi' := by
  obtain ⟨hPtr, hEnd, hAcc, hSh, _, _, _⟩ := hok
  simp only [leb128DescSlotsLive, Bool.and_eq_true, Bool.or_eq_true] at hlive
  obtain ⟨⟨hlP, hlE⟩, hlAZ⟩ := hlive
  have hslotEq : ∀ (s : Slot), s.toNat < ns.toNat → hdrRow.getD s.toNat false = true →
      getSlotD hi s = AVM.frameGet af s := fun s hs hlv =>
    frameLiveRel_getSlotD_eq hrel hs hlv
  refine execLeb128KernelHi_elim hrun fun hmem hOkP hOkE hOkA hOkS r hres hex hsz3 hg' => ?_
  dsimp only at hres
  have hEqP : Frame.get hi desc.sPtr hOkP hhi = AVM.frameGet af desc.sPtr :=
    (getSlotD_eq hOkP hhi).symm.trans (hslotEq desc.sPtr hPtr hlP)
  have hEqE : Frame.get hi desc.sEnd hOkE hhi = AVM.frameGet af desc.sEnd :=
    (getSlotD_eq hOkE hhi).symm.trans (hslotEq desc.sEnd hEnd hlE)
  have hEqAS : (if desc.zeroInit then 0 else Frame.get hi desc.sAcc hOkA hhi) =
      (if desc.zeroInit then 0 else AVM.frameGet af desc.sAcc) ∧
      (if desc.zeroInit then 0 else Frame.get hi desc.sSh hOkS hhi) =
      (if desc.zeroInit then 0 else AVM.frameGet af desc.sSh) := by
    cases hzi : desc.zeroInit
    · rcases hlAZ with h | ⟨hlA, hlS⟩
      · cases hzi.symm.trans h
      · exact ⟨(getSlotD_eq hOkA hhi).symm.trans (hslotEq desc.sAcc hAcc hlA),
          (getSlotD_eq hOkS hhi).symm.trans (hslotEq desc.sSh hSh hlS)⟩
    · exact ⟨rfl, rfl⟩
  subst hex
  let f1 := AVM.frameSet af desc.sPtr r.ptr
  let f2 := AVM.frameSet f1 desc.sAcc r.acc
  let f3 := AVM.frameSet f2 desc.sSh r.sh
  have hlen1 : f1.length = ns.toNat := by simp [f1, AVM.frameSet, hrel.1]
  have hlen2 : f2.length = ns.toNat := by simp [f2, AVM.frameSet, hlen1]
  have hlen3 : f3.length = ns.toNat := by simp [f3, AVM.frameSet, hlen2]
  refine ⟨f3, ?_, hsz3, hlen3, hexitSz, hsz3.symm ▸ hrel.2.2.1, hsz3.symm ▸ hhi,
    fun s hs hlv hokS hszS => ?_⟩
  · unfold execLeb128KernelFrame; rw [ite_eq_left hmem, ← hEqP, ← hEqE, ← hEqAS.1, ← hEqAS.2]
    dsimp only; rw [hres]
  · rw [← getSlotD_eq hokS hszS, hg',
      frameGet_frameSet hlen2 hSh, frameGet_frameSet hlen1 hAcc, frameGet_frameSet hrel.1 hPtr]
    by_cases h3 : s = desc.sSh
    · rw [ite_eq_left h3, ite_eq_left h3]
    by_cases h2 : s = desc.sAcc
    · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_left h2, ite_eq_left h2]
    by_cases h1 : s = desc.sPtr
    · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h2, ite_eq_right h2,
        ite_eq_left h1, ite_eq_left h1]
    rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h2, ite_eq_right h2,
      ite_eq_right h1, ite_eq_right h1]
    exact hslotEq s hs (hprop s.toNat hs hlv
      (fun h => h1 (UInt16.toNat.inj h))
      (fun h => h2 (UInt16.toNat.inj h))
      (fun h => h3 (UInt16.toNat.inj h)))

end LeanQbe.T.FastInterp
