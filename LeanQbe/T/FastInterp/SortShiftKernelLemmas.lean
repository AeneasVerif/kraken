/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.SortShiftKernel
public import LeanQbe.T.FastInterp.KernelProofBase

/-!
# Soundness & Refinement Proofs for `SortShiftKernel` (`LeanQbe.T.FastInterp.SortShiftKernelLemmas`)

Proves `<= std3` (`0` sorry, `0` unsafe, `0` warnings) end-to-end soundness of `SortShiftKernel`:
* `checkSortShiftAt_sound`: concrete `LocalSteps` simulation + `FrameLiveAgree` at `desc.exitOff`.
* `sortShift_concrete_equiv`: `PackedStepRel` + `VMSafeSteps` wire theorem ready for
  `Pack64StdKernelLemmas`.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false

private theorem ss_and_all1 (x : UInt64) : x &&& 0xffffffffffffffff = x :=
  UInt64.toNat.inj (by
    rw [UInt64.toNat_and]; change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt])

private theorem sortCommArg?_spec {a b key out : Slot}
    (h : sortCommArg? a b key = some out) :
    (a = key ∧ b = out ∧ out ≠ key) ∨ (b = key ∧ a = out ∧ out ≠ key) := by
  unfold sortCommArg? at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
    cases h; exact Or.inl ⟨h1.1, rfl, h1.2⟩
  · split at h
    · rename_i h2
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2
      cases h; exact Or.inr ⟨h2.1, rfl, h2.2⟩
    · cases h

private theorem step_shlI {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {d s : Slot} {sh : UInt8} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.shlI d s sh 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hs : Frame.SlotOk hi s) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (getSlotD hi s <<< sh.toUInt64) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
  obtain ⟨hpcLt, hget⟩ := code_at_pc hcode hpc hk
  have hk1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (k + 1) hk1).1; omega
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
    rw [pc_add1_toNat hwf hk1Lt]; omega
  refine ⟨.one hpcLt hmem hhi hget rfl ⟨hd, hs⟩ ?_, hpc1⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [getSlotD_eq hs hhi, ss_and_all1]

private theorem step_lshrI {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {d s : Slot} {sh : UInt8} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.lshrI d s sh))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hs : Frame.SlotOk hi s) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (getSlotD hi s >>> sh.toUInt64) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
  obtain ⟨hpcLt, hget⟩ := code_at_pc hcode hpc hk
  have hk1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (k + 1) hk1).1; omega
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
    rw [pc_add1_toNat hwf hk1Lt]; omega
  refine ⟨.one hpcLt hmem hhi hget rfl ⟨hd, hs⟩ ?_, hpc1⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [getSlotD_eq hs hhi]

private theorem step_addM {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {d a b : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.addM d a b 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (getSlotD hi a + getSlotD hi b) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
  obtain ⟨hpcLt, hget⟩ := code_at_pc hcode hpc hk
  have hk1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (k + 1) hk1).1; omega
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
    rw [pc_add1_toNat hwf hk1Lt]; omega
  refine ⟨.one hpcLt hmem hhi hget rfl ⟨hd, ha, hb⟩ ?_, hpc1⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [getSlotD_eq ha hhi, getSlotD_eq hb hhi, ss_and_all1]

private theorem step_subI1 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {d s : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.subI d s 1 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hs : Frame.SlotOk hi s) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (getSlotD hi s - 1) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
  obtain ⟨hpcLt, hget⟩ := code_at_pc hcode hpc hk
  have hk1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (k + 1) hk1).1; omega
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
    rw [pc_add1_toNat hwf hk1Lt]; omega
  refine ⟨.one hpcLt hmem hhi hget rfl ⟨hd, hs⟩ ?_, hpc1⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [getSlotD_eq hs hhi, ss_and_all1]

private theorem step_st8 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {v a : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.st8 v a))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hv : Frame.SlotOk hi v) (ha : Frame.SlotOk hi a)
    (hfit : (getSlotD hi a).toUSize.toNat + 7 < mem.size) :
    LocalSteps P pc hi mem (pc + 1) hi
      (st8 mem (getSlotD hi a).toUSize (getSlotD hi v) hfit hmem) ∧
      (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
  obtain ⟨hpcLt, hget⟩ := code_at_pc hcode hpc hk
  have hk1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (k + 1) hk1).1; omega
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
    rw [pc_add1_toNat hwf hk1Lt]; omega
  have hfit' : (Frame.get hi a ha hhi).toUSize.toNat + 7 < mem.size := by
    rwa [← getSlotD_eq ha hhi]
  refine ⟨.one hpcLt hmem hhi hget rfl ⟨hv, ha, fun _ _ => hfit'⟩ ?_, hpc1⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [getSlotD_eq hv hhi]
  congr 1
  exact st8_off_congr (by rw [getSlotD_eq ha hhi]) hfit' hfit

private theorem step_ld8 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {d a : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.ld8 d a 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a)
    (hfit : (getSlotD hi a).toUSize.toNat + 7 < mem.size) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (ld8 mem (getSlotD hi a).toUSize hfit hmem) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
  obtain ⟨hpcLt, hget⟩ := code_at_pc hcode hpc hk
  have hk1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (k + 1) hk1).1; omega
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
    rw [pc_add1_toNat hwf hk1Lt]; omega
  have hfit' : (Frame.get hi a ha hhi).toUSize.toNat + 7 < mem.size := by
    rwa [← getSlotD_eq ha hhi]
  refine ⟨.one hpcLt hmem hhi hget rfl ⟨hd, ha, fun _ _ => hfit'⟩ ?_, hpc1⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [ld8_off_congr (by rw [getSlotD_eq ha hhi]) hfit' hfit, ss_and_all1]

private theorem step_jeqI0 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {s : Slot} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.jeqI s 0 tgt))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hs : Frame.SlotOk hi s) :
    let nextPc := if getSlotD hi s == 0 then tgt.toUSize else pc + 1
    LocalSteps P pc hi mem nextPc hi mem ∧
      nextPc.toNat = if getSlotD hi s == 0 then tgt.toNat else fn.entry.toNat + (k + 1) := by
  obtain ⟨hpcLt, hget⟩ := code_at_pc hcode hpc hk
  have hk1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (k + 1) hk1).1; omega
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
    rw [pc_add1_toNat hwf hk1Lt]; omega
  dsimp only
  refine ⟨.one hpcLt hmem hhi hget rfl hs ?_, ?_⟩
  · dsimp only [vmStep0, VM.stepSafeAux]
    rw [getSlotD_eq hs hhi]
  · split
    · exact UInt32.toNat_toUSize tgt
    · exact hpc1

private theorem step_jult {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {a b : Slot} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.jult a b tgt))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    let nextPc := if getSlotD hi a < getSlotD hi b then tgt.toUSize else pc + 1
    LocalSteps P pc hi mem nextPc hi mem ∧
      nextPc.toNat =
        if getSlotD hi a < getSlotD hi b then tgt.toNat else fn.entry.toNat + (k + 1) := by
  obtain ⟨hpcLt, hget⟩ := code_at_pc hcode hpc hk
  have hk1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (k + 1) hk1).1; omega
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
    rw [pc_add1_toNat hwf hk1Lt]; omega
  dsimp only
  refine ⟨.one hpcLt hmem hhi hget rfl ⟨ha, hb⟩ ?_, ?_⟩
  · dsimp only [vmStep0, VM.stepSafeAux]
    rw [getSlotD_eq ha hhi, getSlotD_eq hb hhi]
  · split
    · exact UInt32.toNat_toUSize tgt
    · exact hpc1

private theorem step_jmp {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.jmp tgt))
    (hpc : pc.toNat = fn.entry.toNat + k)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) :
    LocalSteps P pc hi mem tgt.toUSize hi mem ∧ tgt.toUSize.toNat = tgt.toNat := by
  obtain ⟨hpcLt, hget⟩ := code_at_pc hcode hpc hk
  exact ⟨.one hpcLt hmem hhi hget rfl trivial rfl, UInt32.toNat_toUSize tgt⟩

private theorem ss_and_u32_of_lt {x : UInt64} (hx : x.toNat < 2 ^ 32) :
    x &&& 0xffffffff = x :=
  UInt64.toNat.inj (by
    rw [UInt64.toNat_and]; change x.toNat &&& (2 ^ 32 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx])

private theorem ld4_and_all32 (mem : ByteArray) (off : USize)
    (hfit : off.toNat + 3 < mem.size) (hmem : mem.size < USize.size) :
    ld4 mem off hfit hmem &&& 0xffffffff = ld4 mem off hfit hmem := by
  dsimp only [ld4]
  exact ss_and_u32_of_lt (mem.ugetUInt32LE off (by omega)).toBitVec.isLt

private theorem step_mov {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {d s : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.mov d s))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hs : Frame.SlotOk hi s) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (getSlotD hi s) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
  obtain ⟨hpcLt, hget⟩ := code_at_pc hcode hpc hk
  have hk1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (k + 1) hk1).1; omega
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
    rw [pc_add1_toNat hwf hk1Lt]; omega
  refine ⟨.one hpcLt hmem hhi hget rfl ⟨hd, hs⟩ ?_, hpc1⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [getSlotD_eq hs hhi]

private theorem step_subI1_mask {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {d s : Slot} {m : UInt64} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.subI d s 1 m))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hs : Frame.SlotOk hi s) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d ((getSlotD hi s - 1) &&& m) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
  obtain ⟨hpcLt, hget⟩ := code_at_pc hcode hpc hk
  have hk1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (k + 1) hk1).1; omega
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
    rw [pc_add1_toNat hwf hk1Lt]; omega
  refine ⟨.one hpcLt hmem hhi hget rfl ⟨hd, hs⟩ ?_, hpc1⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [getSlotD_eq hs hhi]

private theorem step_juge {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {a b : Slot} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.juge a b tgt))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    let nextPc := if getSlotD hi b ≤ getSlotD hi a then tgt.toUSize else pc + 1
    LocalSteps P pc hi mem nextPc hi mem ∧
      nextPc.toNat =
        if getSlotD hi b ≤ getSlotD hi a then tgt.toNat else fn.entry.toNat + (k + 1) := by
  obtain ⟨hpcLt, hget⟩ := code_at_pc hcode hpc hk
  have hk1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (k + 1) hk1).1; omega
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
    rw [pc_add1_toNat hwf hk1Lt]; omega
  dsimp only
  refine ⟨.one hpcLt hmem hhi hget rfl ⟨ha, hb⟩ ?_, ?_⟩
  · dsimp only [vmStep0, VM.stepSafeAux]
    rw [getSlotD_eq ha hhi, getSlotD_eq hb hhi]
  · split
    · exact UInt32.toNat_toUSize tgt
    · exact hpc1

private theorem step_ld8x0 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {d b i : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.ld8x d b i 0 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b) (hiS : Frame.SlotOk hi i)
    (hfit : (getSlotD hi b + (getSlotD hi i <<< 3)).toUSize.toNat + 7 < mem.size) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (ld8 mem (getSlotD hi b + (getSlotD hi i <<< 3)).toUSize hfit hmem) hd hhi)
      mem ∧
      (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
  obtain ⟨hpcLt, hget⟩ := code_at_pc hcode hpc hk
  have hk1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (k + 1) hk1).1; omega
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
    rw [pc_add1_toNat hwf hk1Lt]; omega
  have hAddr : Frame.get hi b hb hhi + (Frame.get hi i hiS hhi <<< 3) + (0 : UInt64) =
      getSlotD hi b + (getSlotD hi i <<< 3) := by
    rw [UInt64.add_zero, ← getSlotD_eq hb hhi, ← getSlotD_eq hiS hhi]
  have hfit' :
      (Frame.get hi b hb hhi + (Frame.get hi i hiS hhi <<< 3) + (0 : UInt64)).toUSize.toNat + 7 <
        mem.size := by
    rwa [hAddr]
  refine ⟨.one hpcLt hmem hhi hget rfl ⟨hd, hb, hiS, fun _ _ _ => hfit'⟩ ?_, hpc1⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [ld8_off_congr (congrArg UInt64.toUSize hAddr) hfit' hfit, ss_and_all1]

private theorem step_ld4x0 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {d b i : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.ld4x d b i 0 0xffffffff))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b) (hiS : Frame.SlotOk hi i)
    (hfit : (getSlotD hi b + (getSlotD hi i <<< 2)).toUSize.toNat + 3 < mem.size) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (ld4 mem (getSlotD hi b + (getSlotD hi i <<< 2)).toUSize hfit hmem) hd hhi)
      mem ∧
      (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
  obtain ⟨hpcLt, hget⟩ := code_at_pc hcode hpc hk
  have hk1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (k + 1) hk1).1; omega
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
    rw [pc_add1_toNat hwf hk1Lt]; omega
  have hAddr : Frame.get hi b hb hhi + (Frame.get hi i hiS hhi <<< 2) + (0 : UInt64) =
      getSlotD hi b + (getSlotD hi i <<< 2) := by
    rw [UInt64.add_zero, ← getSlotD_eq hb hhi, ← getSlotD_eq hiS hhi]
  have hfit' :
      (Frame.get hi b hb hhi + (Frame.get hi i hiS hhi <<< 2) + (0 : UInt64)).toUSize.toNat + 3 <
        mem.size := by
    rwa [hAddr]
  refine ⟨.one hpcLt hmem hhi hget rfl ⟨hd, hb, hiS, fun _ _ _ => hfit'⟩ ?_, hpc1⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [ld4_off_congr (congrArg UInt64.toUSize hAddr) hfit' hfit, ld4_and_all32]

private theorem step_st4x0 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {v b i : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.st4x v b i 0))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hv : Frame.SlotOk hi v) (hb : Frame.SlotOk hi b) (hiS : Frame.SlotOk hi i)
    (hfit : (getSlotD hi b + (getSlotD hi i <<< 2)).toUSize.toNat + 3 < mem.size) :
    LocalSteps P pc hi mem (pc + 1) hi
      (st4 mem (getSlotD hi b + (getSlotD hi i <<< 2)).toUSize (getSlotD hi v) hfit hmem) ∧
      (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
  obtain ⟨hpcLt, hget⟩ := code_at_pc hcode hpc hk
  have hk1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (k + 1) hk1).1; omega
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (k + 1) := by
    rw [pc_add1_toNat hwf hk1Lt]; omega
  have hAddr : Frame.get hi b hb hhi + (Frame.get hi i hiS hhi <<< 2) + (0 : UInt64) =
      getSlotD hi b + (getSlotD hi i <<< 2) := by
    rw [UInt64.add_zero, ← getSlotD_eq hb hhi, ← getSlotD_eq hiS hhi]
  have hfit' :
      (Frame.get hi b hb hhi + (Frame.get hi i hiS hhi <<< 2) + (0 : UInt64)).toUSize.toNat + 3 <
        mem.size := by
    rwa [hAddr]
  refine ⟨.one hpcLt hmem hhi hget rfl ⟨hv, hb, hiS, fun _ _ _ => hfit'⟩ ?_, hpc1⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [getSlotD_eq hv hhi]
  congr 1
  exact st4_off_congr (congrArg UInt64.toUSize hAddr) hfit' hfit

/-- Extracted single-iteration contract for a validated insertion-sort `SortShiftDesc`. -/
private structure SortShiftContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : SortShiftDesc) : Prop where
  heapNone : desc.heapSiftUp? = none
  exitLiveSz : (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat
  sJLt : desc.sJ.toNat < fn.numSlots.toNat
  sBaseLt : desc.sBase.toNat < fn.numSlots.toNat
  sValLt : desc.sVal.toNat < fn.numSlots.toNat
  sKeyLt : desc.sKey.toNat < fn.numSlots.toNat
  sJNeBase : desc.sJ ≠ desc.sBase
  sJNeVal : desc.sJ ≠ desc.sVal
  sJNeKey : desc.sJ ≠ desc.sKey
  sBaseNeVal : desc.sBase ≠ desc.sVal
  sBaseNeKey : desc.sBase ≠ desc.sKey
  sValNeKey : desc.sVal ≠ desc.sKey
  iter : ∀ (pc : USize) (hi mem : ByteArray) (lim : UInt64)
      (hsz : mem.size < USize.size) (_hhi : hi.size < USize.size)
      (_hns : fn.numSlots.toNat * 8 ≤ hi.size)
      (_hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
      (hfit : (getSlotD hi desc.sBase).toNat + lim.toNat * 8 ≤ mem.size)
      (hjPos : 0 < (getSlotD hi desc.sJ).toNat)
      (hjLt : (getSlotD hi desc.sJ).toNat < lim.toNat),
      let j := getSlotD hi desc.sJ
      let base := getSlotD hi desc.sBase
      let val := getSlotD hi desc.sVal
      let key := getSlotD hi desc.sKey
      let mem1 := st8 mem (base + (j <<< 3)).toUSize val (sortShift_addr_ok hsz hfit hjLt) hsz
      let j1 := j - 1
      if hz : j1 == 0 then
        ∃ pcE hiE, pcE.toNat = fn.entry.toNat + desc.exitOff ∧
          LocalSteps P pc hi mem pcE hiE mem1 ∧
          hiE.size = hi.size ∧
          getSlotD hiE desc.sJ = 0 ∧
          (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ desc.sJ →
            (liveIn.getD desc.exitOff #[]).getD u.toNat false = true →
            getSlotD hiE u = getSlotD hi u)
      else
        have hmem1Sz : mem1.size = mem.size := by
          dsimp only [mem1, st8]; exact ByteArray.size_usetUInt64LE _ _ _ _
        have hj1Nat : j1.toNat = j.toNat - 1 := by
          rw [UInt64.toNat_sub_of_le j 1 (UInt64.le_iff_toNat_le.mpr
            (by rw [show (1 : UInt64).toNat = 1 from rfl]; exact hjPos))]
          rfl
        have hj1Pos : 0 < j1.toNat := by
          have hne : j1 ≠ 0 := fun h => hz (by simp [h])
          have : j1.toNat ≠ 0 := fun h => hne (UInt64.toNat.inj h)
          omega
        have hjm1Nat : (j1 - 1).toNat = j1.toNat - 1 := by
          rw [UInt64.toNat_sub_of_le j1 1 (UInt64.le_iff_toNat_le.mpr
            (by rw [show (1 : UInt64).toNat = 1 from rfl]; exact hj1Pos))]
          rfl
        have hjm1Lt : (j1 - 1).toNat < lim.toNat := by
          have hjLt' : j.toNat < lim.toNat := hjLt; omega
        let v := ld8 mem1 (base + ((j1 - 1) <<< 3)).toUSize
          (sortShift_addr_ok (hmem1Sz ▸ hsz) (hmem1Sz ▸ hfit) hjm1Lt) (hmem1Sz ▸ hsz)
        let k := v >>> desc.sh.toUInt64
        if key < k then
          ∃ pcN hiN, pcN.toNat = fn.entry.toNat + desc.headerOff ∧
            LocalSteps P pc hi mem pcN hiN mem1 ∧
            hiN.size = hi.size ∧
            getSlotD hiN desc.sJ = j1 ∧
            getSlotD hiN desc.sBase = base ∧
            getSlotD hiN desc.sVal = v ∧
            getSlotD hiN desc.sKey = key ∧
            (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ desc.sJ →
              (liveIn.getD desc.exitOff #[]).getD u.toNat false = true →
              getSlotD hiN u = getSlotD hi u)
        else
          ∃ pcE hiE, pcE.toNat = fn.entry.toNat + desc.exitOff ∧
            LocalSteps P pc hi mem pcE hiE mem1 ∧
            hiE.size = hi.size ∧
            getSlotD hiE desc.sJ = j1 ∧
            (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ desc.sJ →
              (liveIn.getD desc.exitOff #[]).getD u.toNat false = true →
              getSlotD hiE u = getSlotD hi u)

private theorem ss_none_elim {α : Type} {P : Prop} {d : α} (h : (none : Option α) = some d) : P :=
  nomatch h
private theorem ss_ite_none {c : Bool} {α : Type} {e : Option α} {d : α}
    (h : (if c then none else e) = some d) : c = false ∧ e = some d := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩
private theorem ss_opt_bind {α β : Type} {o : Option α} {f : α → Option β} {d : β}
    (h : (match o with | some v => f v | _ => none) = some d) : ∃ v, o = some v ∧ f v = some d := by
  cases o with | none => cases h | some v => exact ⟨v, rfl, h⟩
private theorem ss_ite_bind {c : Bool} {α : Type} {t : Option α} {d : α}
    (h : (if c then t else none) = some d) : c = true ∧ t = some d := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩
private theorem ss_ite_some {c : Bool} {α : Type} {x y : α}
    (h : (if c then some x else none) = some y) : c = true ∧ x = y := by
  cases c with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩
private theorem ss_prop_ite {P : Prop} [Decidable P] {α : Type} {t : Option α} {d : α}
    (h : (if P then t else none) = some d) : P ∧ t = some d := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [ite_eq_right hp] at h; cases h
private theorem ss_eq1 {α β : Type} {a b : α} [BEq α] [LawfulBEq α] {x y : β}
    (h : (if a == b then some x else none) = some y) : a = b ∧ x = y :=
  let ⟨hc, hq⟩ := ss_ite_some h; ⟨beq_iff_eq.mp hc, hq⟩
private theorem ss_eq2 {α β γ : Type} {a b : α} [BEq α] [LawfulBEq α]
    {c d : γ} [BEq γ] [LawfulBEq γ] {x y : β}
    (h : (if (a == b && c == d) then some x else none) = some y) : (a = b ∧ c = d) ∧ x = y :=
  let ⟨hc, hq⟩ := ss_ite_some h; let ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hc
  ⟨⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩, hq⟩
private theorem ss_dn {α : Type} {Q : Prop} [Decidable Q] {t : Q → Option α}
    (h : ∀ (hq : Q), t hq = none) : dite Q t (fun _ => none) = none :=
  if hq : Q then (dite_eq_left hq).trans (h hq) else dite_eq_right hq
private theorem ss_peel_g {α β : Type} {f : Option Instr → Option α} {x : Option Instr} {d : α}
    {R : Prop} (p : Instr → Option β) (hn : f none = none)
    (hd : ∀ ins, p ins = none → f (some ins) = none)
    (k : ∀ ins v, x = some ins → p ins = some v → f (some ins) = some d → R) :
    ∀ o, x = o → f o = some d → R := by
  rintro (_ | ins) rfl h; · rw [hn] at h; cases h
  cases hp : p ins with
  | none => rw [hd ins hp] at h; cases h | some v => exact k ins v rfl hp h
private abbrev ssMov : Instr → Option (Slot × Slot) | .mov d a => some (d, a) | _ => none
private theorem ssMov_eq {i d a} : ssMov i = some (d, a) → i = .mov d a := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨⟩ := Option.some.inj h; rfl
private abbrev ssShlI3 : Instr → Option (Slot × Slot)
  | .shlI d a s m => if s == 3 && m == 0xffffffffffffffff then some (d, a) else none | _ => none
private theorem ssShlI3_eq {i d a} : ssShlI3 i = some (d, a) →
    i = .shlI d a 3 0xffffffffffffffff := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := ss_eq2 h; rfl
private abbrev ssAddM64 : Instr → Option (Slot × Slot × Slot)
  | .addM d a b m => if m == 0xffffffffffffffff then some (d, a, b) else none | _ => none
private theorem ssAddM64_eq {i d a b} : ssAddM64 i = some (d, a, b) →
    i = .addM d a b 0xffffffffffffffff := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨rfl, ⟨⟩⟩ := ss_eq1 h; rfl
private abbrev ssSubI1_64 : Instr → Option (Slot × Slot)
  | .subI d a k m => if k == 1 && m == 0xffffffffffffffff then some (d, a) else none | _ => none
private theorem ssSubI1_64_eq {i d a} : ssSubI1_64 i = some (d, a) →
    i = .subI d a 1 0xffffffffffffffff := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := ss_eq2 h; rfl
private abbrev ssSubI1 : Instr → Option (Slot × Slot × UInt64)
  | .subI d a k m => if k == 1 then some (d, a, m) else none | _ => none
private theorem ssSubI1_eq {i d a m} : ssSubI1 i = some (d, a, m) → i = .subI d a 1 m := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨rfl, ⟨⟩⟩ := ss_eq1 h; rfl
private abbrev ssSt8 : Instr → Option (Slot × Slot) | .st8 v a => some (v, a) | _ => none
private theorem ssSt8_eq {i v a} : ssSt8 i = some (v, a) → i = .st8 v a := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨⟩ := Option.some.inj h; rfl
private abbrev ssJeqI0 : Instr → Option (Slot × UInt32)
  | .jeqI a k t => if k == 0 then some (a, t) else none | _ => none
private theorem ssJeqI0_eq {i a t} : ssJeqI0 i = some (a, t) → i = .jeqI a 0 t := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨rfl, ⟨⟩⟩ := ss_eq1 h; rfl
private abbrev ssLd8_64 : Instr → Option (Slot × Slot)
  | .ld8 d a m => if m == 0xffffffffffffffff then some (d, a) else none | _ => none
private theorem ssLd8_64_eq {i d a} : ssLd8_64 i = some (d, a) →
    i = .ld8 d a 0xffffffffffffffff := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨rfl, ⟨⟩⟩ := ss_eq1 h; rfl
private abbrev ssLshrI : Instr → Option (Slot × Slot × UInt8)
  | .lshrI d a s => some (d, a, s) | _ => none
private theorem ssLshrI_eq {i d a s} : ssLshrI i = some (d, a, s) → i = .lshrI d a s := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨⟩ := Option.some.inj h; rfl
private abbrev ssLshrI1 : Instr → Option (Slot × Slot)
  | .lshrI d a s => if s == 1 then some (d, a) else none | _ => none
private theorem ssLshrI1_eq {i d a} : ssLshrI1 i = some (d, a) → i = .lshrI d a 1 := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨rfl, ⟨⟩⟩ := ss_eq1 h; rfl
private abbrev ssJult : Instr → Option (Slot × Slot × UInt32)
  | .jult a b t => some (a, b, t) | _ => none
private theorem ssJult_eq {i a b t} : ssJult i = some (a, b, t) → i = .jult a b t := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨⟩ := Option.some.inj h; rfl
private abbrev ssLd8x0 : Instr → Option (Slot × Slot × Slot)
  | .ld8x d b j dp m =>
    if dp == 0 && m == 0xffffffffffffffff then some (d, b, j) else none
  | _ => none
private theorem ssLd8x0_eq {i d b j} : ssLd8x0 i = some (d, b, j) →
    i = .ld8x d b j 0 0xffffffffffffffff := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := ss_eq2 h; rfl
private abbrev ssJuge : Instr → Option (Slot × Slot × UInt32)
  | .juge a b t => some (a, b, t) | _ => none
private theorem ssJuge_eq {i a b t} : ssJuge i = some (a, b, t) → i = .juge a b t := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨⟩ := Option.some.inj h; rfl
private abbrev ssSt4x0 : Instr → Option (Slot × Slot × Slot)
  | .st4x v b j dp => if dp == 0 then some (v, b, j) else none | _ => none
private theorem ssSt4x0_eq {i v b j} : ssSt4x0 i = some (v, b, j) → i = .st4x v b j 0 := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨rfl, ⟨⟩⟩ := ss_eq1 h; rfl
private abbrev ssLd4x0 : Instr → Option (Slot × Slot × Slot)
  | .ld4x d b j dp m => if dp == 0 && m == 0xffffffff then some (d, b, j) else none | _ => none
private theorem ssLd4x0_eq {i d b j} : ssLd4x0 i = some (d, b, j) →
    i = .ld4x d b j 0 0xffffffff := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := ss_eq2 h; rfl
private abbrev ssJmp : Instr → Option UInt32 | .jmp t => some t | _ => none
private theorem ssJmp_eq {i t} : ssJmp i = some t → i = .jmp t := by
  induction i <;> intro h <;> try exact ss_none_elim h
  obtain ⟨⟩ := Option.some.inj h; rfl
local macro "ss_pg " e:term " , " p:term " , " peq:term " => "
    v:rintroPat " , " h:ident : tactic =>
  `(tactic| ((try dsimp only); generalize h_g : $e = o_g; revert o_g h_g
             refine ss_peel_g $p (Eq.refl none)
               (by intro ins; induction ins <;> intro hp <;>
                   first | exact Eq.refl none |
                     (repeat' (first | exact ss_none_elim hp.symm |
                                 (apply ss_dn; intro h_eq; subst h_eq)))) ?_
             rintro ins_g $v $h:ident hp_g; have he_g := $peq hp_g; subst he_g; clear hp_g))

set_option smartUnfolding false in
private theorem checkSortShiftInsAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : SortShiftDesc}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkSortShiftInsAt fn slice liveIn st = some desc) :
    SortShiftContract P fn liveIn desc := by
  unfold checkSortShiftInsAt at hchk
  focus
    obtain ⟨hpreF, hchk⟩ := ss_ite_none hchk
    have hst11 : st + 11 < slice.size := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hpreF; omega
    revert hchk
    ss_pg slice[st]?, ssShlI3, ssShlI3_eq => ⟨tA0, sJ0⟩, hs0
    ss_pg slice[st + 1]?, ssAddM64, ssAddM64_eq => ⟨tA1, a1, b1⟩, hs1
    ss_pg slice[st + 2]?, ssSubI1_64, ssSubI1_64_eq => ⟨sJ2d, sJ2s⟩, hs2
    ss_pg slice[st + 3]?, ssSt8, ssSt8_eq => ⟨sVal3, tA3⟩, hs3
    ss_pg slice[st + 4]?, ssJeqI0, ssJeqI0_eq => ⟨sJ4, exitPc⟩, hs4
    ss_pg slice[st + 5]?, ssSubI1_64, ssSubI1_64_eq => ⟨tV5, sJ5⟩, hs5
    ss_pg slice[st + 6]?, ssShlI3, ssShlI3_eq => ⟨tV6d, tV6s⟩, hs6
    ss_pg slice[st + 7]?, ssAddM64, ssAddM64_eq => ⟨tV7d, a7, b7⟩, hs7
    ss_pg slice[st + 8]?, ssLd8_64, ssLd8_64_eq => ⟨sVal8, tV8⟩, hs8
    ss_pg slice[st + 9]?, ssLshrI, ssLshrI_eq => ⟨tK9, sVal9, sh⟩, hs9
    ss_pg slice[st + 10]?, ssJult, ssJult_eq => ⟨sKey10, tK10, backPc⟩, hs10
    intro hchk
    obtain ⟨sBase1, hm1, hchk⟩ := ss_opt_bind hchk
    obtain ⟨sBase7, hm7, hchk⟩ := ss_opt_bind hchk
    obtain ⟨heLe, hchk⟩ := ss_prop_ite hchk
    obtain ⟨hcond, hchkEq⟩ := ss_ite_some hchk; rw [← hchkEq]
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hPcs, hRegs⟩, hBds⟩, hCoreD⟩, hTmpD⟩, hDead⟩
    rcases hPcs with ⟨⟨⟨hFall, hExLt⟩, hBackPc⟩, hExSz⟩
    rcases hRegs with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hJ2d, hJ2s⟩, hJ4⟩, hJ5⟩, hA3⟩, hB7⟩, hV6s⟩, hV8⟩, hV8v⟩, hV9⟩, hK10⟩, _hShLt⟩
    subst sJ2d; subst sJ2s; subst sJ4; subst sJ5; subst tA3; subst sBase7
    subst tV6s; subst tV8; subst sVal8; subst sVal9; subst tK10
    rcases hBds with ⟨hJLt, hBLt, hVLt, hKLt, htA0Lt, htA1Lt, htV5Lt, htV6Lt, htV7Lt, htK9Lt⟩
    rcases hCoreD with ⟨⟨⟨⟨⟨hJB, hJV⟩, hJK⟩, hBV⟩, hBK⟩, hVK⟩
    rcases hTmpD with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htA0J, htA0B⟩, htA0V⟩, htA0K⟩, htA1J⟩, htA1B⟩, htA1V⟩, htA1K⟩,
        htV5J⟩, htV5B⟩, htV5K⟩, htV6J⟩, htV6B⟩, htV6K⟩, htV7J⟩, htV7B⟩, htV7K⟩,
        htK9J⟩, htK9B⟩, htK9V⟩, htK9K⟩
    rcases hDead with ⟨hDV, hDA0, hDA1, hDV5, hDV6, hDV7, hDK9⟩
    refine ⟨rfl, hExSz, hJLt, hBLt, hVLt, hKLt, hJB, hJV, hJK, hBV, hBK, hVK, ?_⟩
    intro pc hi mem lim hsz hhi hns hpc hfit hjPos hjLt
    let j := getSlotD hi sJ0
    let base := getSlotD hi sBase1
    let val := getSlotD hi sVal3
    let key := getSlotD hi sKey10
    have hsh3 : (3 : UInt8).toUInt64 = 3 := by decide
    -- Step 0: shlI tA0, sJ0, 3
    have okA0 : Frame.SlotOk hi tA0 := slotOk_of_lt hns htA0Lt
    have okJ0 : Frame.SlotOk hi sJ0 := slotOk_of_lt hns hJLt
    obtain ⟨st0, hpc1⟩ := step_shlI hwf hcode hs0 hpc (by omega) hsz hhi okA0 okJ0
    let hi1 := Frame.set hi tA0 (j <<< 3) okA0 hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size _ _ _ _ _
    have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
    have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
    have hst0' : LocalSteps P pc hi mem (pc + 1) hi1 mem := by rwa [hsh3] at st0
    -- Step 1: addM tA1, a1, b1
    have okA1_1 : Frame.SlotOk hi1 tA1 := slotOk_of_lt hns1 htA1Lt
    have okA0_1 : Frame.SlotOk hi1 tA0 := slotOk_of_lt hns1 htA0Lt
    have okB_1 : Frame.SlotOk hi1 sBase1 := slotOk_of_lt hns1 hBLt
    have hAdd1 : getSlotD hi1 a1 + getSlotD hi1 b1 = base + (j <<< 3) := by
      rcases sortCommArg?_spec hm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rw [getSlotD_set_same okA0 hhi, getSlotD_set_ne okA0 hhi htA0B.symm, UInt64.add_comm]
      · rw [getSlotD_set_same okA0 hhi, getSlotD_set_ne okA0 hhi htA0B.symm]
    have okA1a : Frame.SlotOk hi1 a1 := by
      rcases sortCommArg?_spec hm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact okA0_1
      · exact okB_1
    have okA1b : Frame.SlotOk hi1 b1 := by
      rcases sortCommArg?_spec hm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact okB_1
      · exact okA0_1
    obtain ⟨st1, hpc2⟩ := step_addM hwf hcode hs1 hpc1 (by omega) hsz hhi1 okA1_1 okA1a okA1b
    let hi2 := Frame.set hi1 tA1 (base + (j <<< 3)) okA1_1 hhi1
    have hsz2 : hi2.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz1
    have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := by rw [hsz2]; exact hns
    have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
    have hst1' : LocalSteps P (pc + 1) hi1 mem (pc + 1 + 1) hi2 mem := by rwa [hAdd1] at st1
    -- Step 2: subI sJ0, sJ0, 1
    have okJ_2 : Frame.SlotOk hi2 sJ0 := slotOk_of_lt hns2 hJLt
    have hJ2 : getSlotD hi2 sJ0 = j := by
      rw [getSlotD_set_ne okA1_1 hhi1 htA1J.symm, getSlotD_set_ne okA0 hhi htA0J.symm]
    obtain ⟨st2, hpc3⟩ := step_subI1 hwf hcode hs2 hpc2 (by omega) hsz hhi2 okJ_2 okJ_2
    let hi3 := Frame.set hi2 sJ0 (j - 1) okJ_2 hhi2
    have hsz3 : hi3.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz2
    have hns3 : fn.numSlots.toNat * 8 ≤ hi3.size := by rw [hsz3]; exact hns
    have hhi3 : hi3.size < USize.size := by rw [hsz3]; exact hhi
    have hst2' : LocalSteps P (pc + 1 + 1) hi2 mem (pc + 1 + 1 + 1) hi3 mem := by rwa [hJ2] at st2
    -- Step 3: st8 sVal3, tA1
    have okV_3 : Frame.SlotOk hi3 sVal3 := slotOk_of_lt hns3 hVLt
    have okA1_3 : Frame.SlotOk hi3 tA1 := slotOk_of_lt hns3 htA1Lt
    have hA1_3 : getSlotD hi3 tA1 = base + (j <<< 3) := by
      rw [getSlotD_set_ne okJ_2 hhi2 htA1J, getSlotD_set_same okA1_1 hhi1]
    have hV_3 : getSlotD hi3 sVal3 = val := by
      rw [getSlotD_set_ne okJ_2 hhi2 hJV.symm, getSlotD_set_ne okA1_1 hhi1 htA1V.symm,
        getSlotD_set_ne okA0 hhi htA0V.symm]
    have hfit3 : (getSlotD hi3 tA1).toUSize.toNat + 7 < mem.size := by
      rw [hA1_3]; exact sortShift_addr_ok hsz hfit hjLt
    obtain ⟨st3, hpc4⟩ := step_st8 hwf hcode hs3 hpc3 (by omega) hsz hhi3 okV_3 okA1_3 hfit3
    let mem1 := st8 mem (base + (j <<< 3)).toUSize val (sortShift_addr_ok hsz hfit hjLt) hsz
    have hmem1Sz : mem1.size = mem.size := by
      dsimp only [mem1, st8]; exact ByteArray.size_usetUInt64LE _ _ _ _
    have hst3' : LocalSteps P (pc + 1 + 1 + 1) hi3 mem (pc + 1 + 1 + 1 + 1) hi3 mem1 := by
      have hmEq : st8 mem (getSlotD hi3 tA1).toUSize (getSlotD hi3 sVal3) hfit3 hsz = mem1 := by
        dsimp only [mem1]
        rw [hV_3]
        exact st8_off_congr (by rw [hA1_3]) hfit3 (sortShift_addr_ok hsz hfit hjLt)
      rwa [hmEq] at st3
    have h03 : LocalSteps P pc hi mem (pc + 1 + 1 + 1 + 1) hi3 mem1 :=
      ((hst0'.trans hst1').trans hst2').trans hst3'
    -- Step 4: jeqI sJ0, 0, exitPc
    have okJ_3 : Frame.SlotOk hi3 sJ0 := slotOk_of_lt hns3 hJLt
    have hJ3 : getSlotD hi3 sJ0 = j - 1 := getSlotD_set_same okJ_2 hhi2
    obtain ⟨st4, hpc5⟩ := step_jeqI0 hwf hcode hs4 hpc4 (by omega) (hmem1Sz ▸ hsz) hhi3 okJ_3
    have hPres3 : ∀ u : Slot, u ≠ sJ0 →
        (liveIn.getD (exitPc.toNat - fn.entry.toNat) #[]).getD u.toNat false = true →
        getSlotD hi3 u = getSlotD hi u := fun u huJ hlv => by
      have huA1 : u ≠ tA1 := fun h => by rw [h, hDA1] at hlv; cases hlv
      have huA0 : u ≠ tA0 := fun h => by rw [h, hDA0] at hlv; cases hlv
      rw [getSlotD_set_ne okJ_2 hhi2 huJ, getSlotD_set_ne okA1_1 hhi1 huA1,
        getSlotD_set_ne okA0 hhi huA0]
    dsimp only
    split
    · rename_i hz
      have hJ3z : (getSlotD hi3 sJ0 == 0) = true := by rw [hJ3]; exact hz
      simp only [hJ3z, ↓reduceIte] at st4 hpc5
      have hj0eq : j - 1 = 0 := beq_iff_eq.mp hz
      refine ⟨exitPc.toUSize, hi3, ?_, h03.trans st4, hsz3, by rw [hJ3, hj0eq],
        fun u _ huJ hlv => hPres3 u huJ hlv⟩
      rw [hpc5, Nat.add_sub_of_le heLe]
    · rename_i hz
      have hzF : (j - 1 == 0) = false := Bool.eq_false_iff.mpr hz
      have hJ3nz : (getSlotD hi3 sJ0 == 0) = false := by rw [hJ3]; exact hzF
      simp only [hJ3nz, Bool.false_eq_true, ↓reduceIte] at st4 hpc5
      have h04 := h03.trans st4
      -- Step 5: subI tV5, sJ0, 1
      have okV5_3 : Frame.SlotOk hi3 tV5 := slotOk_of_lt hns3 htV5Lt
      obtain ⟨st5, hpc6⟩ :=
        step_subI1 hwf hcode hs5 hpc5 (by omega) (hmem1Sz ▸ hsz) hhi3 okV5_3 okJ_3
      let hi5 := Frame.set hi3 tV5 (j - 1 - 1) okV5_3 hhi3
      have hsz5 : hi5.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz3
      have hns5 : fn.numSlots.toNat * 8 ≤ hi5.size := by rw [hsz5]; exact hns
      have hhi5 : hi5.size < USize.size := by rw [hsz5]; exact hhi
      have hst5' : LocalSteps P (pc + 1 + 1 + 1 + 1 + 1) hi3 mem1
          (pc + 1 + 1 + 1 + 1 + 1 + 1) hi5 mem1 := by rwa [hJ3] at st5
      -- Step 6: shlI tV6d, tV5, 3
      have okV6_5 : Frame.SlotOk hi5 tV6d := slotOk_of_lt hns5 htV6Lt
      have okV5_5 : Frame.SlotOk hi5 tV5 := slotOk_of_lt hns5 htV5Lt
      obtain ⟨st6, hpc7⟩ :=
        step_shlI hwf hcode hs6 hpc6 (by omega) (hmem1Sz ▸ hsz) hhi5 okV6_5 okV5_5
      let hi6 := Frame.set hi5 tV6d ((j - 1 - 1) <<< 3) okV6_5 hhi5
      have hsz6 : hi6.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz5
      have hns6 : fn.numSlots.toNat * 8 ≤ hi6.size := by rw [hsz6]; exact hns
      have hhi6 : hi6.size < USize.size := by rw [hsz6]; exact hhi
      have hst6' : LocalSteps P (pc + 1 + 1 + 1 + 1 + 1 + 1) hi5 mem1
          (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi6 mem1 := by
        rwa [getSlotD_set_same okV5_3 hhi3, hsh3] at st6
      -- Step 7: addM tV7d, a7, b7
      have okV7_6 : Frame.SlotOk hi6 tV7d := slotOk_of_lt hns6 htV7Lt
      have okV6_6 : Frame.SlotOk hi6 tV6d := slotOk_of_lt hns6 htV6Lt
      have okB_6 : Frame.SlotOk hi6 sBase1 := slotOk_of_lt hns6 hBLt
      have hB6 : getSlotD hi6 sBase1 = base := by
        rw [getSlotD_set_ne okV6_5 hhi5 htV6B.symm, getSlotD_set_ne okV5_3 hhi3 htV5B.symm,
          getSlotD_set_ne okJ_2 hhi2 hJB.symm, getSlotD_set_ne okA1_1 hhi1 htA1B.symm,
          getSlotD_set_ne okA0 hhi htA0B.symm]
      have hAdd7 : getSlotD hi6 a7 + getSlotD hi6 b7 = base + ((j - 1 - 1) <<< 3) := by
        rcases sortCommArg?_spec hm7 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · rw [getSlotD_set_same okV6_5 hhi5, hB6, UInt64.add_comm]
        · rw [getSlotD_set_same okV6_5 hhi5, hB6]
      have ok7a : Frame.SlotOk hi6 a7 := by
        rcases sortCommArg?_spec hm7 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · exact okV6_6
        · exact okB_6
      have ok7b : Frame.SlotOk hi6 b7 := by
        rcases sortCommArg?_spec hm7 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · exact okB_6
        · exact okV6_6
      obtain ⟨st7, hpc8⟩ := step_addM hwf hcode hs7 hpc7 (by omega) (hmem1Sz ▸ hsz) hhi6
        okV7_6 ok7a ok7b
      let hi7 := Frame.set hi6 tV7d (base + ((j - 1 - 1) <<< 3)) okV7_6 hhi6
      have hsz7 : hi7.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz6
      have hns7 : fn.numSlots.toNat * 8 ≤ hi7.size := by rw [hsz7]; exact hns
      have hhi7 : hi7.size < USize.size := by rw [hsz7]; exact hhi
      have hst7' : LocalSteps P (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi6 mem1
          (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi7 mem1 := by rwa [hAdd7] at st7
      -- Step 8: ld8 sVal3, tV7d
      have hj1Nat : (j - 1).toNat = j.toNat - 1 := by
        have hjPos' : 0 < j.toNat := hjPos
        rw [UInt64.toNat_sub_of_le j 1 (UInt64.le_iff_toNat_le.mpr
          (by rw [show (1 : UInt64).toNat = 1 from rfl]; omega))]
        rfl
      have hj1Pos : 0 < (j - 1).toNat := by
        have hne : j - 1 ≠ 0 := fun h => hz (beq_iff_eq.mpr h)
        have : (j - 1).toNat ≠ 0 := fun h => hne (UInt64.toNat.inj h)
        omega
      have hjm1Nat : (j - 1 - 1).toNat = (j - 1).toNat - 1 := by
        rw [UInt64.toNat_sub_of_le (j - 1) 1 (UInt64.le_iff_toNat_le.mpr
          (by rw [show (1 : UInt64).toNat = 1 from rfl]; omega))]
        rfl
      have hjm1Lt : (j - 1 - 1).toNat < lim.toNat := by
        have hjLt' : j.toNat < lim.toNat := hjLt; omega
      have hfit8' := sortShift_addr_ok (hmem1Sz ▸ hsz) (hmem1Sz ▸ hfit) hjm1Lt
      have okV_7 : Frame.SlotOk hi7 sVal3 := slotOk_of_lt hns7 hVLt
      have okV7_7 : Frame.SlotOk hi7 tV7d := slotOk_of_lt hns7 htV7Lt
      have hV7_7 : getSlotD hi7 tV7d = base + ((j - 1 - 1) <<< 3) := getSlotD_set_same okV7_6 hhi6
      have hfit8 : (getSlotD hi7 tV7d).toUSize.toNat + 7 < mem1.size := by rw [hV7_7]; exact hfit8'
      obtain ⟨st8s, hpc9⟩ := step_ld8 hwf hcode hs8 hpc8 (by omega) (hmem1Sz ▸ hsz) hhi7
        okV_7 okV7_7 hfit8
      let v := ld8 mem1 (base + ((j - 1 - 1) <<< 3)).toUSize hfit8' (hmem1Sz ▸ hsz)
      let hi8 := Frame.set hi7 sVal3 v okV_7 hhi7
      have hsz8 : hi8.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz7
      have hns8 : fn.numSlots.toNat * 8 ≤ hi8.size := by rw [hsz8]; exact hns
      have hhi8 : hi8.size < USize.size := by rw [hsz8]; exact hhi
      have hst8' : LocalSteps P (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi7 mem1
          (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi8 mem1 := by
        have hvEq : ld8 mem1 (getSlotD hi7 tV7d).toUSize hfit8 (hmem1Sz ▸ hsz) = v :=
          ld8_off_congr (by rw [hV7_7]) hfit8 hfit8'
        rwa [hvEq] at st8s
      -- Step 9: lshrI tK9, sVal3, sh
      have okK9_8 : Frame.SlotOk hi8 tK9 := slotOk_of_lt hns8 htK9Lt
      have okV_8 : Frame.SlotOk hi8 sVal3 := slotOk_of_lt hns8 hVLt
      obtain ⟨st9, hpc10⟩ := step_lshrI hwf hcode hs9 hpc9 (by omega) (hmem1Sz ▸ hsz) hhi8
        okK9_8 okV_8
      let k := v >>> sh.toUInt64
      let hi9 := Frame.set hi8 tK9 k okK9_8 hhi8
      have hsz9 : hi9.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz8
      have hns9 : fn.numSlots.toNat * 8 ≤ hi9.size := by rw [hsz9]; exact hns
      have hhi9 : hi9.size < USize.size := by rw [hsz9]; exact hhi
      have hst9' : LocalSteps P (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi8 mem1
          (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi9 mem1 := by
        rwa [getSlotD_set_same okV_7 hhi7] at st9
      -- Step 10: jult sKey10, tK9, backPc
      have okKey_9 : Frame.SlotOk hi9 sKey10 := slotOk_of_lt hns9 hKLt
      have okK9_9 : Frame.SlotOk hi9 tK9 := slotOk_of_lt hns9 htK9Lt
      have hKey9 : getSlotD hi9 sKey10 = key := by
        rw [getSlotD_set_ne okK9_8 hhi8 htK9K.symm, getSlotD_set_ne okV_7 hhi7 hVK.symm,
          getSlotD_set_ne okV7_6 hhi6 htV7K.symm, getSlotD_set_ne okV6_5 hhi5 htV6K.symm,
          getSlotD_set_ne okV5_3 hhi3 htV5K.symm, getSlotD_set_ne okJ_2 hhi2 hJK.symm,
          getSlotD_set_ne okA1_1 hhi1 htA1K.symm, getSlotD_set_ne okA0 hhi htA0K.symm]
      have hK9_9 : getSlotD hi9 tK9 = k := getSlotD_set_same okK9_8 hhi8
      obtain ⟨st10, hpc11⟩ := step_jult hwf hcode hs10 hpc10 (by omega) (hmem1Sz ▸ hsz) hhi9
        okKey_9 okK9_9
      have h09 := ((((h04.trans hst5').trans hst6').trans hst7').trans hst8').trans hst9'
      have hJ9 : getSlotD hi9 sJ0 = j - 1 := by
        rw [getSlotD_set_ne okK9_8 hhi8 htK9J.symm, getSlotD_set_ne okV_7 hhi7 hJV,
          getSlotD_set_ne okV7_6 hhi6 htV7J.symm, getSlotD_set_ne okV6_5 hhi5 htV6J.symm,
          getSlotD_set_ne okV5_3 hhi3 htV5J.symm, hJ3]
      have hB9 : getSlotD hi9 sBase1 = base := by
        rw [getSlotD_set_ne okK9_8 hhi8 htK9B.symm, getSlotD_set_ne okV_7 hhi7 hBV,
          getSlotD_set_ne okV7_6 hhi6 htV7B.symm, hB6]
      have hPres9 : ∀ u : Slot, u ≠ sJ0 →
          (liveIn.getD (exitPc.toNat - fn.entry.toNat) #[]).getD u.toNat false = true →
          getSlotD hi9 u = getSlotD hi u := fun u huJ hlv => by
        have huK9 : u ≠ tK9 := fun h => by rw [h, hDK9] at hlv; cases hlv
        have huV : u ≠ sVal3 := fun h => by rw [h, hDV] at hlv; cases hlv
        have huV7 : u ≠ tV7d := fun h => by rw [h, hDV7] at hlv; cases hlv
        have huV6 : u ≠ tV6d := fun h => by rw [h, hDV6] at hlv; cases hlv
        have huV5 : u ≠ tV5 := fun h => by rw [h, hDV5] at hlv; cases hlv
        rw [getSlotD_set_ne okK9_8 hhi8 huK9, getSlotD_set_ne okV_7 hhi7 huV,
          getSlotD_set_ne okV7_6 hhi6 huV7, getSlotD_set_ne okV6_5 hhi5 huV6,
          getSlotD_set_ne okV5_3 hhi3 huV5]
        exact hPres3 u huJ hlv
      split
      · rename_i hlt
        have hlt' : getSlotD hi9 sKey10 < getSlotD hi9 tK9 := by rw [hKey9, hK9_9]; exact hlt
        simp only [hlt', ↓reduceIte] at st10 hpc11
        have hV9 : getSlotD hi9 sVal3 = v := by
          rw [getSlotD_set_ne okK9_8 hhi8 htK9V.symm, getSlotD_set_same okV_7 hhi7]
        refine ⟨backPc.toUSize, hi9, by rw [hpc11, hBackPc], h09.trans st10, hsz9,
          hJ9, hB9, hV9, hKey9, fun u _ huJ hlv => hPres9 u huJ hlv⟩
      · rename_i hlt
        have hlt' : ¬ getSlotD hi9 sKey10 < getSlotD hi9 tK9 := by rw [hKey9, hK9_9]; exact hlt
        simp only [hlt', ↓reduceIte] at st10 hpc11
        unfold sortShiftFallOk at hFall
        rw [Bool.or_eq_true, beq_iff_eq] at hFall
        rcases hFall with hEq11 | hJmp11
        · refine ⟨_, hi9, by rw [hpc11, ← hEq11], h09.trans st10, hsz9, hJ9,
            fun u _ huJ hlv => hPres9 u huJ hlv⟩
        · cases hj11 : slice[st + 11]? with
          | none => rw [hj11] at hJmp11; cases hJmp11
          | some ins11 =>
            rw [hj11] at hJmp11
            cases ins11 with
            | jmp ex2 =>
              have hJmpEq : ex2 = exitPc := beq_iff_eq.mp hJmp11; subst hJmpEq
              obtain ⟨st11, hpc12⟩ := step_jmp hcode hj11 hpc11 (hmem1Sz ▸ hsz) hhi9
              refine ⟨ex2.toUSize, hi9, by rw [hpc12, Nat.add_sub_of_le heLe],
                (h09.trans st10).trans st11, hsz9, hJ9, fun u _ huJ hlv => hPres9 u huJ hlv⟩
            | _ => cases hJmp11

private theorem sortShiftCore_steps {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : SortShiftDesc} (hc : SortShiftContract P fn liveIn desc)
    (lim : UInt64) :
    ∀ (fuel : Nat) (pc : USize) (hi mem : ByteArray)
      (hsz : mem.size < USize.size) (_hhi : hi.size < USize.size)
      (_hns : fn.numSlots.toNat * 8 ≤ hi.size)
      (_hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
      (hfit : (getSlotD hi desc.sBase).toNat + lim.toNat * 8 ≤ mem.size)
      (hjPos : 0 < (getSlotD hi desc.sJ).toNat)
      (hjLt : (getSlotD hi desc.sJ).toNat < lim.toNat)
      (_hfuel : (getSlotD hi desc.sJ).toNat ≤ fuel),
      let r := sortShiftCore (getSlotD hi desc.sBase) (getSlotD hi desc.sKey) desc.sh lim mem
        hsz hfit (getSlotD hi desc.sJ) (getSlotD hi desc.sVal) hjPos hjLt
      ∃ pcE hiE, pcE.toNat = fn.entry.toNat + desc.exitOff ∧
        LocalSteps P pc hi mem pcE hiE r.2 ∧
        hiE.size = hi.size ∧
        getSlotD hiE desc.sJ = r.1 ∧
        (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ desc.sJ →
          (liveIn.getD desc.exitOff #[]).getD u.toNat false = true →
          getSlotD hiE u = getSlotD hi u) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ hjPos _ hfuel; omega
  | succ m ih =>
    intro pc hi mem hsz hhi hns hpc hfit hjPos hjLt hfuel
    have hstep := hc.iter pc hi mem lim hsz hhi hns hpc hfit hjPos hjLt
    dsimp only at hstep
    unfold sortShiftCore
    split at hstep
    · rename_i hz
      simp only [hz]
      exact hstep
    · rename_i hz
      simp only [hz]
      split at hstep
      · rename_i hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨pcN, hiN, hpcN, hstepsN, hszN, hJN, hBN, hVN, hKN, hPresN⟩ := hstep
        have hj1Nat : (getSlotD hi desc.sJ - 1).toNat = (getSlotD hi desc.sJ).toNat - 1 := by
          rw [UInt64.toNat_sub_of_le _ 1 (UInt64.le_iff_toNat_le.mpr
            (by rw [show (1 : UInt64).toNat = 1 from rfl]; omega))]
          rfl
        have hj1Pos : 0 < (getSlotD hi desc.sJ - 1).toNat := by
          have hne : getSlotD hi desc.sJ - 1 ≠ 0 := fun h => hz (by simp [h])
          have : (getSlotD hi desc.sJ - 1).toNat ≠ 0 := fun h => hne (UInt64.toNat.inj h)
          omega
        let mem1 := st8 mem ((getSlotD hi desc.sBase + (getSlotD hi desc.sJ <<< 3))).toUSize
          (getSlotD hi desc.sVal) (sortShift_addr_ok hsz hfit hjLt) hsz
        have hmem1Sz : mem1.size = mem.size := by
          dsimp only [mem1, st8]; exact ByteArray.size_usetUInt64LE _ _ _ _
        have hszM1 : mem1.size < USize.size := hmem1Sz ▸ hsz
        have hfitM1 : (getSlotD hi desc.sBase).toNat + lim.toNat * 8 ≤ mem1.size := hmem1Sz ▸ hfit
        have hfitN : (getSlotD hiN desc.sBase).toNat + lim.toNat * 8 ≤ mem1.size := by
          rw [hBN]; exact hfitM1
        have hrec := ih pcN hiN mem1 hszM1 (hszN ▸ hhi) (hszN ▸ hns) hpcN hfitN
          (by rw [hJN]; exact hj1Pos) (by rw [hJN]; omega) (by rw [hJN]; omega)
        have hjm1Lt : (getSlotD hi desc.sJ - 1 - 1).toNat < lim.toNat := by
          have : (getSlotD hi desc.sJ - 1 - 1).toNat = (getSlotD hi desc.sJ - 1).toNat - 1 := by
            rw [UInt64.toNat_sub_of_le _ 1 (UInt64.le_iff_toNat_le.mpr
              (by rw [show (1 : UInt64).toNat = 1 from rfl]; exact hj1Pos))]
            rfl
          omega
        have hcoreEq :
            sortShiftCore (getSlotD hiN desc.sBase) (getSlotD hiN desc.sKey) desc.sh lim mem1
              hszM1 hfitN (getSlotD hiN desc.sJ) (getSlotD hiN desc.sVal)
              (by rw [hJN]; exact hj1Pos) (by rw [hJN]; omega) =
            sortShiftCore (getSlotD hi desc.sBase) (getSlotD hi desc.sKey) desc.sh lim mem1
              hszM1 hfitM1 (getSlotD hi desc.sJ - 1)
              (ld8 mem1 (getSlotD hi desc.sBase + ((getSlotD hi desc.sJ - 1 - 1) <<< 3)).toUSize
                (sortShift_addr_ok hszM1 hfitM1 hjm1Lt) hszM1)
              hj1Pos (by omega) := by
          simp only [hBN, hKN, hJN, hVN]; rfl
        rw [hcoreEq] at hrec
        obtain ⟨pcE, hiE, hpcE, hstepsE, hszE, hJE, hPresE⟩ := hrec
        refine ⟨pcE, hiE, hpcE, hstepsN.trans hstepsE, hszE.trans hszN, hJE,
          fun u huLt huJ hlv => (hPresE u huLt huJ hlv).trans (hPresN u huLt huJ hlv)⟩
      · rename_i hlt
        simp only [hlt, ↓reduceIte]
        exact hstep

/-! ## Binary Max-Heap Sift-Up Soundness (`checkHeapSiftUpAt_sound`) -/

/-- Extracted single-iteration contract for a validated `HeapSiftUpDesc`. -/
private structure HeapSiftUpContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (d : HeapSiftUpDesc) : Prop where
  exitLiveSz : (liveIn.getD d.exitOff #[]).size = fn.numSlots.toNat
  iter : ∀ (pc : USize) (hi mem : ByteArray) (hpLim : UInt64)
      (hsz : mem.size < USize.size) (_hhi : hi.size < USize.size)
      (_hns : fn.numSlots.toNat * 8 ≤ hi.size)
      (_hpc : pc.toNat = fn.entry.toNat + d.headerOff)
      (hHpFit : (getSlotD hi d.sHp).toNat + hpLim.toNat * 4 ≤ mem.size)
      (hPsFit : (getSlotD hi d.sPs).toNat + (getSlotD hi d.sNvars).toNat * 4 ≤ mem.size)
      (hScFit : (getSlotD hi d.sSc).toNat + (getSlotD hi d.sNvars).toNat * 8 ≤ mem.size)
      (hpLt : (getSlotD hi d.sP).toNat < hpLim.toNat)
      (hppLt : (getSlotD hi d.sPp).toNat < hpLim.toNat)
      (_hpp32 : (getSlotD hi d.sPp).toNat ≤ 0xffffffff)
      (hpvLt : (getSlotD hi d.sPv).toNat < (getSlotD hi d.sNvars).toNat),
      let p := getSlotD hi d.sP
      let pp := getSlotD hi d.sPp
      let pv := getSlotD hi d.sPv
      let hp := getSlotD hi d.sHp
      let ps := getSlotD hi d.sPs
      let sc := getSlotD hi d.sSc
      let nvars := getSlotD hi d.sNvars
      let vsc := getSlotD hi d.sVsc
      let psc := ld8 mem (sc + (pv <<< 3)).toUSize (sortShift_addr_ok hsz hScFit hpvLt) hsz
      if vsc ≤ psc then
        ∃ pcE hiE, pcE.toNat = fn.entry.toNat + d.exitOff ∧
          LocalSteps P pc hi mem pcE hiE mem ∧
          hiE.size = hi.size ∧
          getSlotD hiE d.sPp = p ∧
          (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ d.sPp →
            (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
            getSlotD hiE u = getSlotD hi u)
      else
        let mem1 := st4 mem (hp + (p <<< 2)).toUSize pv
          (heapSiftUp_addr4_ok hsz hHpFit hpLt) hsz
        have hmem1Sz : mem1.size = mem.size := by
          dsimp only [mem1, st4]; exact ByteArray.size_usetUInt32LE _ _ _ _
        let mem2 := st4 mem1 (ps + (pv <<< 2)).toUSize p
          (heapSiftUp_addr4_ok (hmem1Sz ▸ hsz) (hmem1Sz ▸ hPsFit) hpvLt) (hmem1Sz ▸ hsz)
        if hz : pp == 0 then
          ∃ pcE hiE, pcE.toNat = fn.entry.toNat + d.exitOff ∧
            LocalSteps P pc hi mem pcE hiE mem2 ∧
            hiE.size = hi.size ∧
            getSlotD hiE d.sPp = 0 ∧
            (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ d.sPp →
              (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
              getSlotD hiE u = getSlotD hi u)
        else
          have hmem2Sz : mem2.size = mem.size := by
            refine Eq.trans ?_ hmem1Sz
            dsimp only [mem2, st4]; exact ByteArray.size_usetUInt32LE _ _ _ _
          have hppPos : 0 < pp.toNat := by
            have hne : pp ≠ 0 := fun h => hz (by simp [h])
            have : pp.toNat ≠ 0 := fun h => hne (UInt64.toNat.inj h)
            omega
          have hppm1Nat : (pp - 1).toNat = pp.toNat - 1 := by
            rw [UInt64.toNat_sub_of_le pp 1 (UInt64.le_iff_toNat_le.mpr
              (by rw [show (1 : UInt64).toNat = 1 from rfl]; exact hppPos))]
            rfl
          let pp' := (pp - 1) >>> 1
          have hpp'Nat : pp'.toNat = (pp.toNat - 1) / 2 := by
            have hm : UInt64.toNat 1 % 64 = 1 := by decide
            rw [UInt64.toNat_shiftRight, hm, hppm1Nat, Nat.shiftRight_eq_div_pow]
          have hpp'LtLim : pp'.toNat < hpLim.toNat := by
            have : pp.toNat < hpLim.toNat := hppLt; omega
          let pv' := ld4 mem2 (hp + (pp' <<< 2)).toUSize
            (heapSiftUp_addr4_ok (hmem2Sz ▸ hsz) (hmem2Sz ▸ hHpFit) hpp'LtLim) (hmem2Sz ▸ hsz)
          if nvars ≤ pv' then
            ∃ pcE hiE, pcE.toNat = fn.entry.toNat + d.exitOff ∧
              LocalSteps P pc hi mem pcE hiE mem2 ∧
              hiE.size = hi.size ∧
              getSlotD hiE d.sPp = pp ∧
              (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ d.sPp →
                (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
                getSlotD hiE u = getSlotD hi u)
          else
            ∃ pcN hiN, pcN.toNat = fn.entry.toNat + d.headerOff ∧
              LocalSteps P pc hi mem pcN hiN mem2 ∧
              hiN.size = hi.size ∧
              getSlotD hiN d.sP = pp ∧
              getSlotD hiN d.sPp = pp' ∧
              getSlotD hiN d.sPv = pv' ∧
              getSlotD hiN d.sHp = hp ∧
              getSlotD hiN d.sPs = ps ∧
              getSlotD hiN d.sSc = sc ∧
              getSlotD hiN d.sNvars = nvars ∧
              getSlotD hiN d.sVsc = vsc ∧
              (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ d.sPp →
                (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
                getSlotD hiN u = getSlotD hi u)

set_option smartUnfolding false in
private theorem checkHeapSiftUpAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : HeapSiftUpDesc}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkHeapSiftUpAt fn slice liveIn st = some d) :
    HeapSiftUpContract P fn liveIn d := by
  unfold checkHeapSiftUpAt at hchk
  focus
    obtain ⟨hpreF, hchk⟩ := ss_ite_none hchk
    have hst11 : st + 11 < slice.size := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hpreF; omega
    revert hchk
    ss_pg slice[st]?, ssLd8x0, ssLd8x0_eq => ⟨tSc0, sSc0, sPv0⟩, hs0
    ss_pg slice[st + 1]?, ssJuge, ssJuge_eq => ⟨tSc1, sVsc1, restorePc⟩, hs1
    ss_pg slice[st + 2]?, ssSt4x0, ssSt4x0_eq => ⟨sPv2, sHp2, sP2⟩, hs2
    ss_pg slice[st + 3]?, ssSt4x0, ssSt4x0_eq => ⟨sP3, sPs3, sPv3⟩, hs3
    ss_pg slice[st + 4]?, ssJeqI0, ssJeqI0_eq => ⟨sPp4, exitPc⟩, hs4
    ss_pg slice[st + 5]?, ssSubI1, ssSubI1_eq => ⟨tSub5, sPp5, subMask⟩, hs5
    ss_pg slice[st + 6]?, ssLshrI1, ssLshrI1_eq => ⟨tNext6, tSub6⟩, hs6
    ss_pg slice[st + 7]?, ssLd4x0, ssLd4x0_eq => ⟨sPv7, sHp7, tNext7⟩, hs7
    ss_pg slice[st + 8]?, ssJuge, ssJuge_eq => ⟨sPv8, sNvars8, exitPc2⟩, hs8
    ss_pg slice[st + 9]?, ssMov, ssMov_eq => ⟨sP9, sPp9⟩, hs9
    ss_pg slice[st + 10]?, ssMov, ssMov_eq => ⟨sPp10, tNext10⟩, hs10
    ss_pg slice[st + 11]?, ssJmp, ssJmp_eq => backPc, hs11
    intro hchk
    obtain ⟨heLe, hchk⟩ := ss_ite_bind hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at heLe
    rcases heLe with ⟨heRest, heExit⟩
    revert hchk
    ss_pg slice[restorePc.toNat - fn.entry.toNat]?, ssMov, ssMov_eq => ⟨sPpR, sPR⟩, hsRest
    intro hchk
    obtain ⟨hcond, hchkEq⟩ := ss_ite_some hchk; rw [← hchkEq]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨hPcs, hMask⟩, hRegs⟩, hBds⟩, hRoD⟩, hCoreD⟩, hDead⟩
    rcases hPcs with ⟨⟨⟨⟨⟨hExPc2, hBackPc⟩, hRestLt⟩, hExLt⟩, hRestFall⟩, hExSz⟩
    rcases hRegs with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSc1, hPv2⟩, hPv3⟩, hPv7⟩, hPv8⟩, hP3⟩, hP9⟩, hPR⟩, hHp7⟩,
        hPp5⟩, hPp9⟩, hPp10⟩, hPpR⟩, hSub6⟩, hNext7⟩, hNext10⟩
    subst exitPc2; subst tSc1; subst sPv2; subst sPv3; subst sPv7; subst sPv8
    subst sP3; subst sP9; subst sPR; subst sHp7
    subst sPp5; subst sPp9; subst sPp10; subst sPpR
    subst tSub6; subst tNext7; subst tNext10
    rcases hBds with
      ⟨hPLt, hPpLt, hPvLt, hHpLt, hPsLt, hScLt, hNvLt, hVscLt, htScLt, htSubLt, htNextLt⟩
    rcases hRoD with
      ⟨⟨hPHp, hPPs, hPSc, hPNv, hPVsc⟩,
       ⟨hPpHp, hPpPs, hPpSc, hPpNv, hPpVsc⟩,
       ⟨hPvHp, hPvPs, hPvSc, hPvNv, hPvVsc⟩,
       ⟨htScHp, htScPs, htScSc, htScNv, htScVsc⟩,
       ⟨htSubHp, htSubPs, htSubSc, htSubNv, htSubVsc⟩,
       ⟨htNextHp, htNextPs, htNextSc, htNextNv, htNextVsc⟩⟩
    rcases hCoreD with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨hPPp, hPPv⟩, hPpPv⟩, htScP⟩, htScPp⟩, htScPv⟩, htSubPp⟩,
        htNextP⟩, htNextPp⟩, htNextPv⟩
    rcases hDead with ⟨hDP, hDPv, hDtSc, hDtSub, hDtNext⟩
    refine ⟨hExSz, ?_⟩
    intro pc hi mem hpLim hsz hhi hns hpc hHpFit hPsFit hScFit hpLt hppLt hpp32 hpvLt
    let p := getSlotD hi sP2
    let pp := getSlotD hi sPp4
    let pv := getSlotD hi sPv0
    let hp := getSlotD hi sHp2
    let ps := getSlotD hi sPs3
    let sc := getSlotD hi sSc0
    let nvars := getSlotD hi sNvars8
    let vsc := getSlotD hi sVsc1
    have hsh1 : (1 : UInt8).toUInt64 = 1 := by decide
    -- Step 0: ld8x tSc0, sSc0, sPv0, 0, ~0
    have oktSc_0 : Frame.SlotOk hi tSc0 := slotOk_of_lt hns htScLt
    have oksSc_0 : Frame.SlotOk hi sSc0 := slotOk_of_lt hns hScLt
    have oksPv_0 : Frame.SlotOk hi sPv0 := slotOk_of_lt hns hPvLt
    have hfit0 := sortShift_addr_ok hsz hScFit hpvLt
    obtain ⟨st0, hpc1⟩ :=
      step_ld8x0 hwf hcode hs0 hpc (by omega) hsz hhi oktSc_0 oksSc_0 oksPv_0 hfit0
    let psc := ld8 mem (sc + (pv <<< 3)).toUSize hfit0 hsz
    let hi1 := Frame.set hi tSc0 psc oktSc_0 hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size _ _ _ _ _
    have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
    have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
    -- Step 1: juge tSc0, sVsc1, restorePc
    have oktSc_1 : Frame.SlotOk hi1 tSc0 := slotOk_of_lt hns1 htScLt
    have oksVsc_1 : Frame.SlotOk hi1 sVsc1 := slotOk_of_lt hns1 hVscLt
    have htSc1_val : getSlotD hi1 tSc0 = psc := getSlotD_set_same oktSc_0 hhi
    have hsVsc1_val : getSlotD hi1 sVsc1 = vsc := getSlotD_set_ne oktSc_0 hhi htScVsc.symm
    obtain ⟨st1, hpc2⟩ := step_juge hwf hcode hs1 hpc1 (by omega) hsz hhi1 oktSc_1 oksVsc_1
    have hPres1 : ∀ u : Slot,
        (liveIn.getD (exitPc.toNat - fn.entry.toNat) #[]).getD u.toNat false = true →
        getSlotD hi1 u = getSlotD hi u := fun u hlv => by
      have hutSc : u ≠ tSc0 := fun h => by rw [h, hDtSc] at hlv; cases hlv
      exact getSlotD_set_ne oktSc_0 hhi hutSc
    dsimp only
    split
    · -- Branch 1: vsc ≤ psc -> jump to restorePc, execute `mov sPp4, sP2`, fallthrough/jmp exitPc
      rename_i hgeSc
      have hge1 : getSlotD hi1 sVsc1 ≤ getSlotD hi1 tSc0 := by
        rw [hsVsc1_val, htSc1_val]; exact hgeSc
      simp only [hge1, ↓reduceIte] at st1 hpc2
      have hpcR :
          restorePc.toUSize.toNat = fn.entry.toNat + (restorePc.toNat - fn.entry.toNat) := by
        rw [hpc2, Nat.add_sub_of_le heRest]
      have hRest1Lt : restorePc.toNat - fn.entry.toNat + 1 < slice.size := by
        unfold heapRestoreFallOk at hRestFall
        rw [Bool.or_eq_true, beq_iff_eq] at hRestFall
        rcases hRestFall with hEq | hJmp
        · omega
        · cases hj : slice[restorePc.toNat - fn.entry.toNat + 1]? with
          | none => rw [hj] at hJmp; cases hJmp
          | some _ => exact Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at hj
      have oksPp_1 : Frame.SlotOk hi1 sPp4 := slotOk_of_lt hns1 hPpLt
      have oksP_1 : Frame.SlotOk hi1 sP2 := slotOk_of_lt hns1 hPLt
      have hP1 : getSlotD hi1 sP2 = p := getSlotD_set_ne oktSc_0 hhi htScP.symm
      obtain ⟨stR, hpcR1⟩ :=
        step_mov hwf hcode hsRest hpcR hRest1Lt hsz hhi1 oksPp_1 oksP_1
      let hiR := Frame.set hi1 sPp4 p oksPp_1 hhi1
      have hszR : hiR.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz1
      have hhiR : hiR.size < USize.size := by rw [hszR]; exact hhi
      have hstR' : LocalSteps P restorePc.toUSize hi1 mem (restorePc.toUSize + 1) hiR mem := by
        rwa [hP1] at stR
      have hPpR_val : getSlotD hiR sPp4 = p := getSlotD_set_same oksPp_1 hhi1
      have hPresR : ∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ sPp4 →
          (liveIn.getD (exitPc.toNat - fn.entry.toNat) #[]).getD u.toNat false = true →
          getSlotD hiR u = getSlotD hi u := fun u _ huPp hlv => by
        rw [getSlotD_set_ne oksPp_1 hhi1 huPp]; exact hPres1 u hlv
      unfold heapRestoreFallOk at hRestFall
      rw [Bool.or_eq_true, beq_iff_eq] at hRestFall
      rcases hRestFall with hEq | hJmp
      · refine ⟨restorePc.toUSize + 1, hiR, by rw [hpcR1, ← hEq],
          (st0.trans st1).trans hstR', hszR, hPpR_val, hPresR⟩
      · cases hj : slice[restorePc.toNat - fn.entry.toNat + 1]? with
        | none => rw [hj] at hJmp; cases hJmp
        | some insJ =>
          rw [hj] at hJmp
          cases insJ with
          | jmp ex2 =>
            have hJmpEq : ex2 = exitPc := beq_iff_eq.mp hJmp; subst hJmpEq
            obtain ⟨stJ, hpcJ⟩ := step_jmp hcode hj hpcR1 hsz hhiR
            refine ⟨ex2.toUSize, hiR, by rw [hpcJ, Nat.add_sub_of_le heExit],
              ((st0.trans st1).trans hstR').trans stJ, hszR, hPpR_val, hPresR⟩
          | _ => cases hJmp
    · -- Branch 2: psc < vsc
      rename_i hltSc
      have hlt1 : ¬ getSlotD hi1 sVsc1 ≤ getSlotD hi1 tSc0 := by
        rw [hsVsc1_val, htSc1_val]; exact hltSc
      simp only [hlt1, ↓reduceIte] at st1 hpc2
      have h01 := st0.trans st1
      -- Step 2: st4x sPv0, sHp2, sP2, 0
      have oksPv_1 : Frame.SlotOk hi1 sPv0 := slotOk_of_lt hns1 hPvLt
      have oksHp_1 : Frame.SlotOk hi1 sHp2 := slotOk_of_lt hns1 hHpLt
      have oksP_1 : Frame.SlotOk hi1 sP2 := slotOk_of_lt hns1 hPLt
      have hPv1 : getSlotD hi1 sPv0 = pv := getSlotD_set_ne oktSc_0 hhi htScPv.symm
      have hHp1 : getSlotD hi1 sHp2 = hp := getSlotD_set_ne oktSc_0 hhi htScHp.symm
      have hP1 : getSlotD hi1 sP2 = p := getSlotD_set_ne oktSc_0 hhi htScP.symm
      have hfit2' := heapSiftUp_addr4_ok hsz hHpFit hpLt
      have hfit2 : (getSlotD hi1 sHp2 + (getSlotD hi1 sP2 <<< 2)).toUSize.toNat + 3 < mem.size := by
        rw [hHp1, hP1]; exact hfit2'
      obtain ⟨st2, hpc3⟩ :=
        step_st4x0 hwf hcode hs2 hpc2 (by omega) hsz hhi1 oksPv_1 oksHp_1 oksP_1 hfit2
      let mem1 := st4 mem (hp + (p <<< 2)).toUSize pv hfit2' hsz
      have hmem1Sz : mem1.size = mem.size := by
        dsimp only [mem1, st4]; exact ByteArray.size_usetUInt32LE _ _ _ _
      have hst2' : LocalSteps P (pc + 1 + 1) hi1 mem (pc + 1 + 1 + 1) hi1 mem1 := by
        have hmEq : st4 mem (getSlotD hi1 sHp2 + (getSlotD hi1 sP2 <<< 2)).toUSize
            (getSlotD hi1 sPv0) hfit2 hsz = mem1 := by
          dsimp only [mem1]; rw [hPv1]
          exact st4_off_congr (by rw [hHp1, hP1]) hfit2 hfit2'
        rwa [hmEq] at st2
      -- Step 3: st4x sP2, sPs3, sPv0, 0
      have oksPs_1 : Frame.SlotOk hi1 sPs3 := slotOk_of_lt hns1 hPsLt
      have hPs1 : getSlotD hi1 sPs3 = ps := getSlotD_set_ne oktSc_0 hhi htScPs.symm
      have hfit3' := heapSiftUp_addr4_ok (hmem1Sz ▸ hsz) (hmem1Sz ▸ hPsFit) hpvLt
      have hfit3 : (getSlotD hi1 sPs3 + (getSlotD hi1 sPv0 <<< 2)).toUSize.toNat + 3 <
          mem1.size := by
        rw [hPs1, hPv1]; exact hfit3'
      obtain ⟨st3, hpc4⟩ :=
        step_st4x0 hwf hcode hs3 hpc3 (by omega) (hmem1Sz ▸ hsz) hhi1 oksP_1 oksPs_1 oksPv_1 hfit3
      let mem2 := st4 mem1 (ps + (pv <<< 2)).toUSize p hfit3' (hmem1Sz ▸ hsz)
      have hmem2Sz : mem2.size = mem.size := by
        refine Eq.trans ?_ hmem1Sz
        dsimp only [mem2, st4]; exact ByteArray.size_usetUInt32LE _ _ _ _
      have hst3' : LocalSteps P (pc + 1 + 1 + 1) hi1 mem1 (pc + 1 + 1 + 1 + 1) hi1 mem2 := by
        have hmEq : st4 mem1 (getSlotD hi1 sPs3 + (getSlotD hi1 sPv0 <<< 2)).toUSize
            (getSlotD hi1 sP2) hfit3 (hmem1Sz ▸ hsz) = mem2 := by
          dsimp only [mem2]; rw [hP1]
          exact st4_off_congr (by rw [hPs1, hPv1]) hfit3 hfit3'
        rwa [hmEq] at st3
      -- Step 4: jeqI sPp4, 0, exitPc
      have oksPp_1 : Frame.SlotOk hi1 sPp4 := slotOk_of_lt hns1 hPpLt
      have hPp1 : getSlotD hi1 sPp4 = pp := getSlotD_set_ne oktSc_0 hhi htScPp.symm
      obtain ⟨st4s, hpc5⟩ :=
        step_jeqI0 hwf hcode hs4 hpc4 (by omega) (hmem2Sz ▸ hsz) hhi1 oksPp_1
      have h03 := (h01.trans hst2').trans hst3'
      split
      · -- Sub-branch 2a: pp == 0 -> jump directly to exitPc
        rename_i hz
        have hPp1z : (getSlotD hi1 sPp4 == 0) = true := by rw [hPp1]; exact hz
        simp only [hPp1z, ↓reduceIte] at st4s hpc5
        have hpp0eq : pp = 0 := beq_iff_eq.mp hz
        refine ⟨exitPc.toUSize, hi1, by rw [hpc5, Nat.add_sub_of_le heExit],
          h03.trans st4s, hsz1, by rw [hPp1, hpp0eq],
          fun u _ _ hlv => hPres1 u hlv⟩
      · -- Sub-branch 2b: pp != 0
        rename_i hz
        have hzF : (pp == 0) = false := Bool.eq_false_iff.mpr hz
        have hPp1nz : (getSlotD hi1 sPp4 == 0) = false := by rw [hPp1]; exact hzF
        simp only [hPp1nz, Bool.false_eq_true, ↓reduceIte] at st4s hpc5
        have h04 := h03.trans st4s
        have hppPos : 0 < pp.toNat := by
          have hne : pp ≠ 0 := fun h => hz (beq_iff_eq.mpr h)
          have : pp.toNat ≠ 0 := fun h => hne (UInt64.toNat.inj h)
          omega
        have hppm1Nat : (pp - 1).toNat = pp.toNat - 1 := by
          rw [UInt64.toNat_sub_of_le pp 1 (UInt64.le_iff_toNat_le.mpr
            (by rw [show (1 : UInt64).toNat = 1 from rfl]; exact hppPos))]
          rfl
        have hSubMaskEq : (pp - 1) &&& subMask = pp - 1 := by
          rcases hMask with rfl | rfl
          · have hlt32 : (pp - 1).toNat < 2 ^ 32 := by
              have : pp.toNat ≤ 0xffffffff := hpp32; omega
            exact ss_and_u32_of_lt hlt32
          · exact ss_and_all1 (pp - 1)
        -- Step 5: subI tSub5, sPp4, 1, subMask
        have oktSub_1 : Frame.SlotOk hi1 tSub5 := slotOk_of_lt hns1 htSubLt
        obtain ⟨st5, hpc6⟩ :=
          step_subI1_mask hwf hcode hs5 hpc5 (by omega) (hmem2Sz ▸ hsz) hhi1 oktSub_1 oksPp_1
        let hi5 := Frame.set hi1 tSub5 (pp - 1) oktSub_1 hhi1
        have hsz5 : hi5.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz1
        have hns5 : fn.numSlots.toNat * 8 ≤ hi5.size := by rw [hsz5]; exact hns
        have hhi5 : hi5.size < USize.size := by rw [hsz5]; exact hhi
        have hst5' : LocalSteps P (pc + 1 + 1 + 1 + 1 + 1) hi1 mem2
            (pc + 1 + 1 + 1 + 1 + 1 + 1) hi5 mem2 := by
          rwa [hPp1, hSubMaskEq] at st5
        -- Step 6: lshrI tNext6, tSub5, 1
        have oktNext_5 : Frame.SlotOk hi5 tNext6 := slotOk_of_lt hns5 htNextLt
        have oktSub_5 : Frame.SlotOk hi5 tSub5 := slotOk_of_lt hns5 htSubLt
        obtain ⟨st6, hpc7⟩ :=
          step_lshrI hwf hcode hs6 hpc6 (by omega) (hmem2Sz ▸ hsz) hhi5 oktNext_5 oktSub_5
        let pp' := (pp - 1) >>> 1
        let hi6 := Frame.set hi5 tNext6 pp' oktNext_5 hhi5
        have hsz6 : hi6.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz5
        have hns6 : fn.numSlots.toNat * 8 ≤ hi6.size := by rw [hsz6]; exact hns
        have hhi6 : hi6.size < USize.size := by rw [hsz6]; exact hhi
        have hst6' : LocalSteps P (pc + 1 + 1 + 1 + 1 + 1 + 1) hi5 mem2
            (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi6 mem2 := by
          rwa [getSlotD_set_same oktSub_1 hhi1, hsh1] at st6
        -- Step 7: ld4x sPv0, sHp2, tNext6, 0, 0xffffffff
        have hpp'Nat : pp'.toNat = (pp.toNat - 1) / 2 := by
          have hm : UInt64.toNat 1 % 64 = 1 := by decide
          rw [UInt64.toNat_shiftRight, hm, hppm1Nat, Nat.shiftRight_eq_div_pow]
        have hpp'LtLim : pp'.toNat < hpLim.toNat := by
          have : pp.toNat < hpLim.toNat := hppLt; omega
        have oksPv_6 : Frame.SlotOk hi6 sPv0 := slotOk_of_lt hns6 hPvLt
        have oksHp_6 : Frame.SlotOk hi6 sHp2 := slotOk_of_lt hns6 hHpLt
        have oktNext_6 : Frame.SlotOk hi6 tNext6 := slotOk_of_lt hns6 htNextLt
        have hHp6 : getSlotD hi6 sHp2 = hp := by
          rw [getSlotD_set_ne oktNext_5 hhi5 htNextHp.symm,
            getSlotD_set_ne oktSub_1 hhi1 htSubHp.symm, hHp1]
        have hNext6 : getSlotD hi6 tNext6 = pp' := getSlotD_set_same oktNext_5 hhi5
        have hfit7' := heapSiftUp_addr4_ok (hmem2Sz ▸ hsz) (hmem2Sz ▸ hHpFit) hpp'LtLim
        have hfit7 :
            (getSlotD hi6 sHp2 + (getSlotD hi6 tNext6 <<< 2)).toUSize.toNat + 3 < mem2.size := by
          rw [hHp6, hNext6]; exact hfit7'
        obtain ⟨st7, hpc8⟩ :=
          step_ld4x0 hwf hcode hs7 hpc7 (by omega) (hmem2Sz ▸ hsz) hhi6
            oksPv_6 oksHp_6 oktNext_6 hfit7
        let pv' := ld4 mem2 (hp + (pp' <<< 2)).toUSize hfit7' (hmem2Sz ▸ hsz)
        let hi7 := Frame.set hi6 sPv0 pv' oksPv_6 hhi6
        have hsz7 : hi7.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz6
        have hns7 : fn.numSlots.toNat * 8 ≤ hi7.size := by rw [hsz7]; exact hns
        have hhi7 : hi7.size < USize.size := by rw [hsz7]; exact hhi
        have hst7' : LocalSteps P (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi6 mem2
            (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi7 mem2 := by
          have hvEq : ld4 mem2 (getSlotD hi6 sHp2 + (getSlotD hi6 tNext6 <<< 2)).toUSize
              hfit7 (hmem2Sz ▸ hsz) = pv' :=
            ld4_off_congr (by rw [hHp6, hNext6]) hfit7 hfit7'
          rwa [hvEq] at st7
        -- Step 8: juge sPv0, sNvars8, exitPc
        have oksPv_7 : Frame.SlotOk hi7 sPv0 := slotOk_of_lt hns7 hPvLt
        have oksNv_7 : Frame.SlotOk hi7 sNvars8 := slotOk_of_lt hns7 hNvLt
        have hPv7_val : getSlotD hi7 sPv0 = pv' := getSlotD_set_same oksPv_6 hhi6
        have hNv7_val : getSlotD hi7 sNvars8 = nvars := by
          rw [getSlotD_set_ne oksPv_6 hhi6 hPvNv.symm,
            getSlotD_set_ne oktNext_5 hhi5 htNextNv.symm,
            getSlotD_set_ne oktSub_1 hhi1 htSubNv.symm,
            getSlotD_set_ne oktSc_0 hhi htScNv.symm]
        have hPp7_val : getSlotD hi7 sPp4 = pp := by
          rw [getSlotD_set_ne oksPv_6 hhi6 hPpPv,
            getSlotD_set_ne oktNext_5 hhi5 htNextPp.symm,
            getSlotD_set_ne oktSub_1 hhi1 htSubPp.symm, hPp1]
        have hPres7 : ∀ u : Slot,
            (liveIn.getD (exitPc.toNat - fn.entry.toNat) #[]).getD u.toNat false = true →
            getSlotD hi7 u = getSlotD hi u := fun u hlv => by
          have huPv : u ≠ sPv0 := fun h => by rw [h, hDPv] at hlv; cases hlv
          have huNext : u ≠ tNext6 := fun h => by rw [h, hDtNext] at hlv; cases hlv
          have huSub : u ≠ tSub5 := fun h => by rw [h, hDtSub] at hlv; cases hlv
          rw [getSlotD_set_ne oksPv_6 hhi6 huPv, getSlotD_set_ne oktNext_5 hhi5 huNext,
            getSlotD_set_ne oktSub_1 hhi1 huSub]
          exact hPres1 u hlv
        obtain ⟨st8s, hpc9⟩ :=
          step_juge hwf hcode hs8 hpc8 (by omega) (hmem2Sz ▸ hsz) hhi7 oksPv_7 oksNv_7
        have h07 := ((h04.trans hst5').trans hst6').trans hst7'
        split
        · -- Sub-branch 2b-i: nvars ≤ pv' -> jump directly to exitPc (sPp4 == pp)
          rename_i hgeNv
          have hge7 : getSlotD hi7 sNvars8 ≤ getSlotD hi7 sPv0 := by
            rw [hNv7_val, hPv7_val]; exact hgeNv
          simp only [hge7, ↓reduceIte] at st8s hpc9
          refine ⟨exitPc.toUSize, hi7, by rw [hpc9, Nat.add_sub_of_le heExit],
            h07.trans st8s, hsz7, hPp7_val, fun u _ _ hlv => hPres7 u hlv⟩
        · -- Sub-branch 2b-ii: pv' < nvars -> mov sP2, sPp4; mov sPp4, tNext6; jmp backPc
          rename_i hltNv
          have hlt7 : ¬ getSlotD hi7 sNvars8 ≤ getSlotD hi7 sPv0 := by
            rw [hNv7_val, hPv7_val]; exact hltNv
          simp only [hlt7, ↓reduceIte] at st8s hpc9
          -- Step 9: mov sP2, sPp4
          have oksP_7 : Frame.SlotOk hi7 sP2 := slotOk_of_lt hns7 hPLt
          have oksPp_7 : Frame.SlotOk hi7 sPp4 := slotOk_of_lt hns7 hPpLt
          obtain ⟨st9, hpc10⟩ :=
            step_mov hwf hcode hs9 hpc9 (by omega) (hmem2Sz ▸ hsz) hhi7 oksP_7 oksPp_7
          let hi9 := Frame.set hi7 sP2 pp oksP_7 hhi7
          have hsz9 : hi9.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz7
          have hns9 : fn.numSlots.toNat * 8 ≤ hi9.size := by rw [hsz9]; exact hns
          have hhi9 : hi9.size < USize.size := by rw [hsz9]; exact hhi
          have hst9' : LocalSteps P (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi7 mem2
              (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi9 mem2 := by
            rwa [hPp7_val] at st9
          -- Step 10: mov sPp4, tNext6
          have oksPp_9 : Frame.SlotOk hi9 sPp4 := slotOk_of_lt hns9 hPpLt
          have oktNext_9 : Frame.SlotOk hi9 tNext6 := slotOk_of_lt hns9 htNextLt
          have hNext9 : getSlotD hi9 tNext6 = pp' := by
            rw [getSlotD_set_ne oksP_7 hhi7 htNextP,
              getSlotD_set_ne oksPv_6 hhi6 htNextPv, hNext6]
          obtain ⟨st10, hpc11⟩ :=
            step_mov hwf hcode hs10 hpc10 (by omega) (hmem2Sz ▸ hsz) hhi9 oksPp_9 oktNext_9
          let hi10 := Frame.set hi9 sPp4 pp' oksPp_9 hhi9
          have hsz10 : hi10.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz9
          have hhi10 : hi10.size < USize.size := by rw [hsz10]; exact hhi
          have hst10' : LocalSteps P (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi9 mem2
              (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi10 mem2 := by
            rwa [hNext9] at st10
          -- Step 11: jmp backPc
          obtain ⟨st11, hpc12⟩ := step_jmp hcode hs11 hpc11 (hmem2Sz ▸ hsz) hhi10
          have h0_11 := (((h07.trans st8s).trans hst9').trans hst10').trans st11
          have hP10 : getSlotD hi10 sP2 = pp := by
            rw [getSlotD_set_ne oksPp_9 hhi9 hPPp, getSlotD_set_same oksP_7 hhi7]
          have hPp10_val : getSlotD hi10 sPp4 = pp' := getSlotD_set_same oksPp_9 hhi9
          have hPv10 : getSlotD hi10 sPv0 = pv' := by
            rw [getSlotD_set_ne oksPp_9 hhi9 hPpPv.symm,
              getSlotD_set_ne oksP_7 hhi7 hPPv.symm, hPv7_val]
          have hHp10 : getSlotD hi10 sHp2 = hp := by
            rw [getSlotD_set_ne oksPp_9 hhi9 hPpHp.symm,
              getSlotD_set_ne oksP_7 hhi7 hPHp.symm,
              getSlotD_set_ne oksPv_6 hhi6 hPvHp.symm, hHp6]
          have hPs10 : getSlotD hi10 sPs3 = ps := by
            rw [getSlotD_set_ne oksPp_9 hhi9 hPpPs.symm,
              getSlotD_set_ne oksP_7 hhi7 hPPs.symm,
              getSlotD_set_ne oksPv_6 hhi6 hPvPs.symm,
              getSlotD_set_ne oktNext_5 hhi5 htNextPs.symm,
              getSlotD_set_ne oktSub_1 hhi1 htSubPs.symm, hPs1]
          have hSc10 : getSlotD hi10 sSc0 = sc := by
            rw [getSlotD_set_ne oksPp_9 hhi9 hPpSc.symm,
              getSlotD_set_ne oksP_7 hhi7 hPSc.symm,
              getSlotD_set_ne oksPv_6 hhi6 hPvSc.symm,
              getSlotD_set_ne oktNext_5 hhi5 htNextSc.symm,
              getSlotD_set_ne oktSub_1 hhi1 htSubSc.symm,
              getSlotD_set_ne oktSc_0 hhi htScSc.symm]
          have hNv10 : getSlotD hi10 sNvars8 = nvars := by
            rw [getSlotD_set_ne oksPp_9 hhi9 hPpNv.symm,
              getSlotD_set_ne oksP_7 hhi7 hPNv.symm, hNv7_val]
          have hVsc10 : getSlotD hi10 sVsc1 = vsc := by
            rw [getSlotD_set_ne oksPp_9 hhi9 hPpVsc.symm,
              getSlotD_set_ne oksP_7 hhi7 hPVsc.symm,
              getSlotD_set_ne oksPv_6 hhi6 hPvVsc.symm,
              getSlotD_set_ne oktNext_5 hhi5 htNextVsc.symm,
              getSlotD_set_ne oktSub_1 hhi1 htSubVsc.symm, hsVsc1_val]
          have hPres10 : ∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ sPp4 →
              (liveIn.getD (exitPc.toNat - fn.entry.toNat) #[]).getD u.toNat false = true →
              getSlotD hi10 u = getSlotD hi u := fun u _ huPp hlv => by
            have huP : u ≠ sP2 := fun h => by rw [h, hDP] at hlv; cases hlv
            rw [getSlotD_set_ne oksPp_9 hhi9 huPp, getSlotD_set_ne oksP_7 hhi7 huP]
            exact hPres7 u hlv
          exact ⟨backPc.toUSize, hi10, by rw [hpc12, hBackPc], h0_11, hsz10,
            hP10, hPp10_val, hPv10, hHp10, hPs10, hSc10, hNv10, hVsc10, hPres10⟩

private theorem heapSiftUpCore_steps {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {d : HeapSiftUpDesc} (hc : HeapSiftUpContract P fn liveIn d) (hpLim : UInt64) :
    ∀ (fuel : Nat) (pc : USize) (hi mem : ByteArray)
      (hsz : mem.size < USize.size) (_hhi : hi.size < USize.size)
      (_hns : fn.numSlots.toNat * 8 ≤ hi.size)
      (_hpc : pc.toNat = fn.entry.toNat + d.headerOff)
      (hHpFit : (getSlotD hi d.sHp).toNat + hpLim.toNat * 4 ≤ mem.size)
      (hPsFit : (getSlotD hi d.sPs).toNat + (getSlotD hi d.sNvars).toNat * 4 ≤ mem.size)
      (hScFit : (getSlotD hi d.sSc).toNat + (getSlotD hi d.sNvars).toNat * 8 ≤ mem.size)
      (hpLt : (getSlotD hi d.sP).toNat < hpLim.toNat)
      (hppLt : (getSlotD hi d.sPp).toNat < hpLim.toNat)
      (hpp32 : (getSlotD hi d.sPp).toNat ≤ 0xffffffff)
      (hpvLt : (getSlotD hi d.sPv).toNat < (getSlotD hi d.sNvars).toNat)
      (_hfuel : (getSlotD hi d.sPp).toNat ≤ fuel),
      let r := heapSiftUpCore
        (getSlotD hi d.sHp) (getSlotD hi d.sPs) (getSlotD hi d.sSc)
        (getSlotD hi d.sNvars) (getSlotD hi d.sVsc) hpLim mem
        hsz hHpFit hPsFit hScFit
        (getSlotD hi d.sP) (getSlotD hi d.sPp) (getSlotD hi d.sPv)
        hpLt hppLt hpp32 hpvLt
      ∃ pcE hiE, pcE.toNat = fn.entry.toNat + d.exitOff ∧
        LocalSteps P pc hi mem pcE hiE r.2 ∧
        hiE.size = hi.size ∧
        getSlotD hiE d.sPp = r.1 ∧
        (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ d.sPp →
          (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
          getSlotD hiE u = getSlotD hi u) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pc hi mem hsz hhi hns hpc hHpFit hPsFit hScFit hpLt hppLt hpp32 hpvLt hfuel
    have hppZ : getSlotD hi d.sPp = 0 := UInt64.toNat.inj (by change _ = 0; omega)
    have hppBeq : (getSlotD hi d.sPp == 0) = true := beq_iff_eq.mpr hppZ
    have hstep :=
      hc.iter pc hi mem hpLim hsz hhi hns hpc hHpFit hPsFit hScFit hpLt hppLt hpp32 hpvLt
    dsimp only at hstep
    unfold heapSiftUpCore
    split at hstep
    · rename_i hgeSc
      simp only [hgeSc, ↓reduceIte]
      exact hstep
    · rename_i hltSc
      simp only [hltSc, ↓reduceIte, hppBeq, ↓reduceDIte] at hstep ⊢
      exact hstep
  | succ m ih =>
    intro pc hi mem hsz hhi hns hpc hHpFit hPsFit hScFit hpLt hppLt hpp32 hpvLt hfuel
    have hstep :=
      hc.iter pc hi mem hpLim hsz hhi hns hpc hHpFit hPsFit hScFit hpLt hppLt hpp32 hpvLt
    dsimp only at hstep
    unfold heapSiftUpCore
    split at hstep
    · rename_i hgeSc
      simp only [hgeSc, ↓reduceIte]
      exact hstep
    · rename_i hltSc
      simp only [hltSc, ↓reduceIte]
      split at hstep
      · rename_i hz
        simp only [hz]
        exact hstep
      · rename_i hz
        simp only [hz]
        split at hstep
        · rename_i hgeNv
          simp only [hgeNv, ↓reduceDIte]
          exact hstep
        · rename_i hltNv
          simp only [hltNv, ↓reduceDIte]
          obtain ⟨pcN, hiN, hpcN, hstepsN, hszN,
            hPN, hPpN, hPvN, hHpN, hPsN, hScN, hNvN, hVscN, hPresN⟩ := hstep
          have hppPos : 0 < (getSlotD hi d.sPp).toNat := by
            have hne : getSlotD hi d.sPp ≠ 0 := fun h => hz (by simp [h])
            have : (getSlotD hi d.sPp).toNat ≠ 0 := fun h => hne (UInt64.toNat.inj h)
            omega
          have hppm1Nat : (getSlotD hi d.sPp - 1).toNat = (getSlotD hi d.sPp).toNat - 1 := by
            rw [UInt64.toNat_sub_of_le _ 1 (UInt64.le_iff_toNat_le.mpr
              (by rw [show (1 : UInt64).toNat = 1 from rfl]; exact hppPos))]
            rfl
          have hpp'Nat : ((getSlotD hi d.sPp - 1) >>> 1).toNat =
              ((getSlotD hi d.sPp).toNat - 1) / 2 := by
            have hm : UInt64.toNat 1 % 64 = 1 := by decide
            rw [UInt64.toNat_shiftRight, hm, hppm1Nat, Nat.shiftRight_eq_div_pow]
          have hpp'LtPp : ((getSlotD hi d.sPp - 1) >>> 1).toNat < (getSlotD hi d.sPp).toNat := by
            omega
          have hpp'LtLim : ((getSlotD hi d.sPp - 1) >>> 1).toNat < hpLim.toNat := by omega
          let mem1 := st4 mem (getSlotD hi d.sHp + (getSlotD hi d.sP <<< 2)).toUSize
            (getSlotD hi d.sPv) (heapSiftUp_addr4_ok hsz hHpFit hpLt) hsz
          have hmem1Sz : mem1.size = mem.size := by
            dsimp only [mem1, st4]; exact ByteArray.size_usetUInt32LE _ _ _ _
          let mem2 := st4 mem1 (getSlotD hi d.sPs + (getSlotD hi d.sPv <<< 2)).toUSize
            (getSlotD hi d.sP)
            (heapSiftUp_addr4_ok (hmem1Sz ▸ hsz) (hmem1Sz ▸ hPsFit) hpvLt) (hmem1Sz ▸ hsz)
          have hmem2Sz : mem2.size = mem.size := by
            refine Eq.trans ?_ hmem1Sz
            dsimp only [mem2, st4]; exact ByteArray.size_usetUInt32LE _ _ _ _
          have hszM2 : mem2.size < USize.size := hmem2Sz ▸ hsz
          have hHpFitM2 : (getSlotD hi d.sHp).toNat + hpLim.toNat * 4 ≤ mem2.size :=
            hmem2Sz ▸ hHpFit
          have hPsFitM2 :
              (getSlotD hi d.sPs).toNat + (getSlotD hi d.sNvars).toNat * 4 ≤ mem2.size :=
            hmem2Sz ▸ hPsFit
          have hScFitM2 :
              (getSlotD hi d.sSc).toNat + (getSlotD hi d.sNvars).toNat * 8 ≤ mem2.size :=
            hmem2Sz ▸ hScFit
          let pv' := ld4 mem2 (getSlotD hi d.sHp + (((getSlotD hi d.sPp - 1) >>> 1) <<< 2)).toUSize
            (heapSiftUp_addr4_ok hszM2 hHpFitM2 hpp'LtLim) hszM2
          have hpv'Lt : pv'.toNat < (getSlotD hi d.sNvars).toNat := by
            have : ¬ (getSlotD hi d.sNvars).toNat ≤ pv'.toNat :=
              fun h => hltNv (UInt64.le_iff_toNat_le.mpr h)
            omega
          have hHpFitN : (getSlotD hiN d.sHp).toNat + hpLim.toNat * 4 ≤ mem2.size := by
            rw [hHpN]; exact hHpFitM2
          have hPsFitN :
              (getSlotD hiN d.sPs).toNat + (getSlotD hiN d.sNvars).toNat * 4 ≤ mem2.size := by
            rw [hPsN, hNvN]; exact hPsFitM2
          have hScFitN :
              (getSlotD hiN d.sSc).toNat + (getSlotD hiN d.sNvars).toNat * 8 ≤ mem2.size := by
            rw [hScN, hNvN]; exact hScFitM2
          have hrec := ih pcN hiN mem2 hszM2 (hszN ▸ hhi) (hszN ▸ hns) hpcN
            hHpFitN hPsFitN hScFitN
            (by rw [hPN]; exact hppLt)
            (by rw [hPpN]; exact hpp'LtLim)
            (by rw [hPpN]; omega)
            (by rw [hPvN, hNvN]; exact hpv'Lt)
            (by rw [hPpN]; omega)
          have hcoreEq :
              heapSiftUpCore (getSlotD hiN d.sHp) (getSlotD hiN d.sPs) (getSlotD hiN d.sSc)
                (getSlotD hiN d.sNvars) (getSlotD hiN d.sVsc) hpLim mem2
                hszM2 hHpFitN hPsFitN hScFitN
                (getSlotD hiN d.sP) (getSlotD hiN d.sPp) (getSlotD hiN d.sPv)
                (by rw [hPN]; exact hppLt) (by rw [hPpN]; exact hpp'LtLim)
                (by rw [hPpN]; omega) (by rw [hPvN, hNvN]; exact hpv'Lt) =
              heapSiftUpCore (getSlotD hi d.sHp) (getSlotD hi d.sPs) (getSlotD hi d.sSc)
                (getSlotD hi d.sNvars) (getSlotD hi d.sVsc) hpLim mem2
                hszM2 hHpFitM2 hPsFitM2 hScFitM2
                (getSlotD hi d.sPp) ((getSlotD hi d.sPp - 1) >>> 1) pv'
                hppLt hpp'LtLim (by omega) hpv'Lt := by
            simp only [hHpN, hPsN, hScN, hNvN, hVscN, hPN, hPpN, hPvN]; rfl
          rw [hcoreEq] at hrec
          obtain ⟨pcE, hiE, hpcE, hstepsE, hszE, hPpE, hPresE⟩ := hrec
          refine ⟨pcE, hiE, hpcE, hstepsN.trans hstepsE, hszE.trans hszN, hPpE,
            fun u huLt huPp hlv => (hPresE u huLt huPp hlv).trans (hPresN u huLt huPp hlv)⟩

private theorem checkHeapSiftUpAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : HeapSiftUpDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkHeapSiftUpAt fn slice liveIn st = some d)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execHeapSiftUpHi d hi mem hhi = .ok () hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + d.exitOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD d.exitOff #[]) hiEnd hi' := by
  have hc := checkHeapSiftUpAt_contract hwf hcode hchk
  unfold execHeapSiftUpHi at hexec
  split at hexec
  · rename_i hsU
    have hs := heapSlotsByteOkU_props hhi hsU
    dsimp only at hexec
    split at hexec
    · rename_i hok
      have hp := heapSiftUpBounds_props hok
      have hEqP : getSlotD hi d.sP = Frame.get hi d.sP hs.1 hhi := getSlotD_eq hs.1 hhi
      have hEqPp : getSlotD hi d.sPp = Frame.get hi d.sPp hs.2.1 hhi := getSlotD_eq hs.2.1 hhi
      have hEqPv : getSlotD hi d.sPv = Frame.get hi d.sPv hs.2.2.1 hhi := getSlotD_eq hs.2.2.1 hhi
      have hEqHp : getSlotD hi d.sHp = Frame.get hi d.sHp hs.2.2.2.1 hhi :=
        getSlotD_eq hs.2.2.2.1 hhi
      have hEqPs : getSlotD hi d.sPs = Frame.get hi d.sPs hs.2.2.2.2.1 hhi :=
        getSlotD_eq hs.2.2.2.2.1 hhi
      have hEqSc : getSlotD hi d.sSc = Frame.get hi d.sSc hs.2.2.2.2.2.1 hhi :=
        getSlotD_eq hs.2.2.2.2.2.1 hhi
      have hEqNv : getSlotD hi d.sNvars = Frame.get hi d.sNvars hs.2.2.2.2.2.2.1 hhi :=
        getSlotD_eq hs.2.2.2.2.2.2.1 hhi
      have hEqVsc : getSlotD hi d.sVsc = Frame.get hi d.sVsc hs.2.2.2.2.2.2.2 hhi :=
        getSlotD_eq hs.2.2.2.2.2.2.2 hhi
      rcases hr : heapSiftUpCore
          (Frame.get hi d.sHp hs.2.2.2.1 hhi)
          (Frame.get hi d.sPs hs.2.2.2.2.1 hhi)
          (Frame.get hi d.sSc hs.2.2.2.2.2.1 hhi)
          (Frame.get hi d.sNvars hs.2.2.2.2.2.2.1 hhi)
          (Frame.get hi d.sVsc hs.2.2.2.2.2.2.2 hhi)
          (heapLimU64 (Frame.get hi d.sP hs.1 hhi) (Frame.get hi d.sPp hs.2.1 hhi))
          mem hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
          (Frame.get hi d.sP hs.1 hhi)
          (Frame.get hi d.sPp hs.2.1 hhi)
          (Frame.get hi d.sPv hs.2.2.1 hhi)
          hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2 with
        ⟨ppFinal, mem1'⟩
      simp only [hr, KernelLinOut.ok.injEq, true_and] at hexec
      obtain ⟨rfl, rfl⟩ := hexec
      let hpLim := heapLimU64 (Frame.get hi d.sP hs.1 hhi) (Frame.get hi d.sPp hs.2.1 hhi)
      have hHpFit : (getSlotD hi d.sHp).toNat + hpLim.toNat * 4 ≤ mem.size := hEqHp ▸ hp.2.1
      have hPsFit : (getSlotD hi d.sPs).toNat + (getSlotD hi d.sNvars).toNat * 4 ≤ mem.size := by
        rw [hEqPs, hEqNv]; exact hp.2.2.1
      have hScFit : (getSlotD hi d.sSc).toNat + (getSlotD hi d.sNvars).toNat * 8 ≤ mem.size := by
        rw [hEqSc, hEqNv]; exact hp.2.2.2.1
      have hpvLt : (getSlotD hi d.sPv).toNat < (getSlotD hi d.sNvars).toNat := by
        rw [hEqPv, hEqNv]; exact hp.2.2.2.2.2.2.2
      obtain ⟨pcE, hiE, hpcE, hsteps, hszE, hPpE, hPres⟩ :=
        heapSiftUpCore_steps hc hpLim (getSlotD hi d.sPp).toNat pc hi mem
          hmem hhi hns hpc hHpFit hPsFit hScFit
          (hEqP ▸ hp.2.2.2.2.1) (hEqPp ▸ hp.2.2.2.2.2.1) (hEqPp ▸ hp.2.2.2.2.2.2.1)
          hpvLt (Nat.le_refl _)
      have hcoreEq :
          heapSiftUpCore
            (getSlotD hi d.sHp) (getSlotD hi d.sPs) (getSlotD hi d.sSc)
            (getSlotD hi d.sNvars) (getSlotD hi d.sVsc) hpLim mem
            hmem hHpFit hPsFit hScFit
            (getSlotD hi d.sP) (getSlotD hi d.sPp) (getSlotD hi d.sPv)
            (hEqP ▸ hp.2.2.2.2.1) (hEqPp ▸ hp.2.2.2.2.2.1) (hEqPp ▸ hp.2.2.2.2.2.2.1) hpvLt =
          (ppFinal, mem1') := by
        simp only [hEqHp, hEqPs, hEqSc, hEqNv, hEqVsc, hEqP, hEqPp, hEqPv]; exact hr
      rw [hcoreEq] at hsteps hPpE
      refine ⟨pcE, hiE, hpcE, hsteps, ?_⟩
      have hszSet : (Frame.set hi d.sPp ppFinal hs.2.1 hhi).size = hi.size :=
        Frame.set_size _ _ _ _ _
      have hnsSet : fn.numSlots.toNat * 8 ≤ (Frame.set hi d.sPp ppFinal hs.2.1 hhi).size := by
        rw [hszSet]; exact hns
      have hhiSet : (Frame.set hi d.sPp ppFinal hs.2.1 hhi).size < USize.size := by
        rw [hszSet]; exact hhi
      refine ⟨hc.exitLiveSz, hszE ▸ hns, hszE ▸ hhi, hnsSet, hhiSet, ?_⟩
      intro s hsLt hlv hA hB hszA hszB
      rw [← getSlotD_eq hA hszA, ← getSlotD_eq hB hszB]
      by_cases heq : s = d.sPp
      · subst heq
        rw [getSlotD_set_same hs.2.1 hhi, hPpE]
      · rw [getSlotD_set_ne hs.2.1 hhi heq, hPres s hsLt heq hlv]
    · cases hexec
  · cases hexec

/-- **End-to-End `SortShiftKernel` Soundness (`checkSortShiftAt_sound`):**
Whenever `checkSortShiftAt fn slice liveIn st = some desc` and `execSortShiftHi` succeeds with
`(hi', mem')`, concrete execution takes `≥ 1` safe non-call/non-ret steps to `fn.entry +
desc.exitOff`
with exact memory `mem'` and `FrameLiveAgree` at `desc.exitOff` (`<= std3`). -/
public theorem checkSortShiftAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : SortShiftDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkSortShiftAt fn slice liveIn st = some desc)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execSortShiftHi desc hi mem hhi = .ok () hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' := by
  have hbound := prog_wf_fn_code_bound hwf hfn
  have hcode := extractSlice_code_props hbound hslice
  unfold checkSortShiftAt at hchk
  cases hIns : checkSortShiftInsAt fn slice liveIn st with
  | none =>
    rw [hIns] at hchk
    simp only [Option.map_eq_some_iff] at hchk
    obtain ⟨hd, hHeap, rfl⟩ := hchk
    unfold execSortShiftHi at hexec
    dsimp only [SortShiftDesc.ofHeapSiftUp] at hexec hpc ⊢
    exact checkHeapSiftUpAt_sound hwf hcode hHeap hmem hhi hns hpc hexec
  | some dIns =>
    rw [hIns] at hchk
    injection hchk with hdEq; subst dIns
    have hc := checkSortShiftInsAt_contract hwf hcode hIns
    unfold execSortShiftHi at hexec
    simp only [hc.heapNone] at hexec
    have okJ : desc.sJ.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hc.sJLt
    have okB : desc.sBase.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hc.sBaseLt
    have okV : desc.sVal.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hc.sValLt
    have okK : desc.sKey.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hc.sKeyLt
    simp only [okJ, okB, okV, okK, ↓reduceDIte] at hexec
    split at hexec
    · rename_i hok
      have hp := sortShiftBounds_props hok
      have hlimN : (Frame.get hi desc.sJ okJ hhi + 1).toNat =
          (Frame.get hi desc.sJ okJ hhi).toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hp.2.2.1]
      have hEqJ : getSlotD hi desc.sJ = Frame.get hi desc.sJ okJ hhi := getSlotD_eq okJ hhi
      have hEqB : getSlotD hi desc.sBase = Frame.get hi desc.sBase okB hhi := getSlotD_eq okB hhi
      have hEqV : getSlotD hi desc.sVal = Frame.get hi desc.sVal okV hhi := getSlotD_eq okV hhi
      have hEqK : getSlotD hi desc.sKey = Frame.get hi desc.sKey okK hhi := getSlotD_eq okK hhi
      rcases hr : sortShiftCore (Frame.get hi desc.sBase okB hhi) (Frame.get hi desc.sKey okK hhi)
          desc.sh (Frame.get hi desc.sJ okJ hhi + 1) mem hp.1 (hlimN ▸ hp.2.2.2)
          (Frame.get hi desc.sJ okJ hhi) (Frame.get hi desc.sVal okV hhi) hp.2.1 (by omega) with
        ⟨jFinal, mem1'⟩
      simp only [hr, KernelLinOut.ok.injEq, true_and] at hexec
      obtain ⟨rfl, rfl⟩ := hexec
      have hfit : (getSlotD hi desc.sBase).toNat +
          (Frame.get hi desc.sJ okJ hhi + 1).toNat * 8 ≤ mem.size := by
        rw [hEqB, hlimN]; exact hp.2.2.2
      obtain ⟨pcE, hiE, hpcE, hsteps, hszE, hJE, hPres⟩ := sortShiftCore_steps hc
        (Frame.get hi desc.sJ okJ hhi + 1) (getSlotD hi desc.sJ).toNat pc hi mem
        hmem hhi hns hpc hfit (hEqJ ▸ hp.2.1) (by rw [hEqJ, hlimN]; omega) (Nat.le_refl _)
      have hcoreEq :
          sortShiftCore (getSlotD hi desc.sBase) (getSlotD hi desc.sKey) desc.sh
            (Frame.get hi desc.sJ okJ hhi + 1) mem hmem hfit
            (getSlotD hi desc.sJ) (getSlotD hi desc.sVal) (hEqJ ▸ hp.2.1)
            (by rw [hEqJ, hlimN]; omega) =
          (jFinal, mem1') := by
        simp only [hEqB, hEqK, hEqJ, hEqV]; exact hr
      rw [hcoreEq] at hsteps hJE
      refine ⟨pcE, hiE, hpcE, hsteps, ?_⟩
      have hszSet : (Frame.set hi desc.sJ jFinal okJ hhi).size = hi.size :=
        Frame.set_size _ _ _ _ _
      have hnsSet : fn.numSlots.toNat * 8 ≤ (Frame.set hi desc.sJ jFinal okJ hhi).size := by
        rw [hszSet]; exact hns
      have hhiSet : (Frame.set hi desc.sJ jFinal okJ hhi).size < USize.size := by
        rw [hszSet]; exact hhi
      refine ⟨hc.exitLiveSz, hszE ▸ hns, hszE ▸ hhi, hnsSet, hhiSet, ?_⟩
      intro s hs hlv hA hB hszA hszB
      rw [← getSlotD_eq hA hszA, ← getSlotD_eq hB hszB]
      by_cases heq : s = desc.sJ
      · subst heq
        rw [getSlotD_set_same okJ hhi, hJE]
      · rw [getSlotD_set_ne okJ hhi heq, hPres s hs heq hlv]
    · cases hexec

/-- **Concrete `PackedStepRel` + `VMSafeSteps` Wire Theorem (`sortShift_concrete_equiv`):**
Directly feeds `Pack64StdKernelLemmas.packStepSpec_of_packedStepRel_liveAgree` (`<= std3`). -/
public theorem sortShift_concrete_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : SortShiftDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray} {bank : CallBank}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkSortShiftAt fn slice liveIn st = some desc)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execSortShiftHi desc hi mem hhi = .ok () hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem' bank) ∧
      (∀ stk rc, VMSafeSteps P ⟨pc, hi, mem, stk, rc⟩ ⟨pcEnd, hiEnd, mem', stk, rc⟩) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' := by
  obtain ⟨pcEnd, hiEnd, hpcE, hloc, hag⟩ :=
    checkSortShiftAt_sound hwf hfn hslice hchk hmem hhi hns hpc hexec
  exact ⟨pcEnd, hiEnd, hpcE, hloc.toPackedStepRel hbank,
    fun stk rc => hloc.toVMSafeSteps stk rc, hag⟩

end LeanQbe.T.FastInterp
