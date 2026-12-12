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

/-! ## 1. Pointer, Load-Byte & Conditional Helpers -/

private theorem if_true_eq {α : Type _} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := ite_eq_left hp

private theorem if_false_eq {α : Type _} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := ite_eq_right hp

private theorem lIte_eq {α : Type} {d : Slot} {a b : α} : (if d = d then a else b) = a := by simp

private theorem lIte_ne {α : Type} {s d : Slot} {a b : α} (h : s ≠ d) :
    (if s = d then a else b) = b := by simp [h]

private theorem u64_toUSize_eq {mem : ByteArray} (hmem : mem.size < USize.size)
    {ptr : UInt64} (hptr : ptr.toNat < mem.size) :
    ptr.toUSize.toNat = ptr.toNat := by
  have hsz2 : mem.size < 2 ^ System.Platform.numBits := hmem
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]

private theorem ld1_eq_getElem {mem : ByteArray} (hmem : mem.size < USize.size)
    {ptr : UInt64} (hptr : ptr.toNat < mem.size) (h : ptr.toUSize.toNat < mem.size) :
    ld1 mem ptr.toUSize h = (mem[ptr.toNat]'hptr).toUInt64 := by
  unfold ld1; congr 1
  simp only [ByteArray.uget, ByteArray.getElem_eq_getElem_data]
  have heq := u64_toUSize_eq hmem hptr
  have hcongr : ∀ {a b : Nat} (ha : a < mem.data.size) (hb : b < mem.data.size),
      a = b → mem.data[a]'ha = mem.data[b]'hb := fun _ _ e => by subst e; rfl
  exact hcongr h hptr heq

/-- Slots outside `{sPtr, sAcc, sSh, sByte, sLo, sTmp}` are preserved. -/
private def LebUntouched (d : Leb128KernelDesc) (s : Slot) : Prop :=
  s ≠ d.sPtr ∧ s ≠ d.sAcc ∧ s ≠ d.sSh ∧ s ≠ d.sByte ∧ s ≠ d.sLo ∧ s ≠ d.sTmp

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
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
    rw [pc_add1_toNat hwf (by have := (hcode (off + 1) hnext).1; omega), hpc]; omega
  have hOkP := slotOk_of_lt hns hsPtr
  have hOkE := slotOk_of_lt hns hsEnd
  cases ptrCmpGe <;> simp only [Bool.false_eq_true, ↓reduceIte] at hget
  · obtain ⟨hpcLt, hcode'⟩ := code_at_pc hcode hpc hget
    refine ⟨if Frame.get hi sPtr hOkP hhi == Frame.get hi sEnd hOkE hhi then tgt.toUSize
        else pc + 1,
      ?_, .one hpcLt hmem hhi hcode' rfl ⟨hOkP, hOkE⟩ rfl⟩
    rw [← getSlotD_eq hOkP hhi, ← getSlotD_eq hOkE hhi]
    unfold leb128AtEnd; simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rw [UInt32.toNat_toUSize]; omega
    · exact hpc1
  · obtain ⟨hpcLt, hcode'⟩ := code_at_pc hcode hpc hget
    refine ⟨if Frame.get hi sEnd hOkE hhi ≤ Frame.get hi sPtr hOkP hhi then tgt.toUSize
        else pc + 1,
      ?_, .one hpcLt hmem hhi hcode' rfl ⟨hOkP, hOkE⟩ rfl⟩
    rw [← getSlotD_eq hOkP hhi, ← getSlotD_eq hOkE hhi]
    unfold leb128AtEnd; simp only [↓reduceIte, decide_eq_true_eq]
    split
    · rw [UInt32.toNat_toUSize]; omega
    · exact hpc1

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
  have hbd5 := (hcode (off + 5) hnext).1
  have hpc1E : (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
    rw [pc_add1_toNat hwf (by omega), hpc]; omega
  have hpc2E : (pc + 1 + 1).toNat = fn.entry.toNat + (off + 2) := by
    rw [pc_add1_toNat hwf (by omega), hpc1E]; omega
  have hpc3E : (pc + 1 + 1 + 1).toNat = fn.entry.toNat + (off + 3) := by
    rw [pc_add1_toNat hwf (by omega), hpc2E]; omega
  have hpc4E : (pc + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (off + 4) := by
    rw [pc_add1_toNat hwf (by omega), hpc3E]; omega
  have hpc5E : (pc + 1 + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (off + 5) := by
    rw [pc_add1_toNat hwf (by omega), hpc4E]; omega
  obtain ⟨hpc0, hc0⟩ := code_at_pc hcode hpc h0
  obtain ⟨hpc1, hc1⟩ := code_at_pc hcode hpc1E h1
  obtain ⟨hpc2, hc2⟩ := code_at_pc hcode hpc2E h2
  obtain ⟨hpc3, hc3⟩ := code_at_pc hcode hpc3E h3
  have hOkB0 := slotOk_of_lt hns hvp.byteLt
  have hOkP0 := slotOk_of_lt hns hvp.ptrLt
  have hptrUsz : (Frame.get hi d.sPtr hOkP0 hhi).toUSize.toNat < mem.size := by
    rw [← getSlotD_eq hOkP0 hhi, u64_toUSize_eq hmem hptrIn]; exact hptrIn
  have hins0 : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (.ld1 d.sByte d.sPtr 0xff) :=
    ⟨hOkB0, hOkP0, fun _ _ => hptrUsz⟩
  let b := mem[(getSlotD hi d.sPtr).toNat]'hptrIn
  have hvB : (ld1 mem (Frame.get hi d.sPtr hOkP0 hhi).toUSize hptrUsz) &&& 0xff = b.toUInt64 := by
    have hge := getSlotD_eq hOkP0 hhi
    have hptrIn' : (Frame.get hi d.sPtr hOkP0 hhi).toNat < mem.size := hge ▸ hptrIn
    have hcongr : ∀ {a c : Nat} (ha : a < mem.size) (hc : c < mem.size),
        a = c → mem[a]'ha = mem[c]'hc := fun _ _ e => by subst e; rfl
    rw [(ld1_eq_getElem hmem hptrIn' hptrUsz).trans
      (congrArg UInt8.toUInt64 (hcongr hptrIn' hptrIn (congrArg UInt64.toNat hge.symm))),
      u8_toUInt64_and_ff]
  obtain ⟨hi1, hhi1Eq, hsz1, hg1⟩ := setSlot_opaque (v := b.toUInt64) hOkB0 hhi
  have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
  have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := hsz1.symm ▸ hns
  have hs0 : LocalSteps P pc hi mem (pc + 1) hi1 mem :=
    .one hpc0 hmem hhi hc0 rfl hins0
      (by dsimp only [vmStep0, VM.stepSafeAux]; rw [hvB, hhi1Eq])
  have hOkP1 := slotOk_of_lt hns1 hvp.ptrLt
  have hp1Eq : getSlotD hi1 d.sPtr = getSlotD hi d.sPtr := by rw [hg1, lIte_ne hvp.bytePtr.symm]
  let ptr1 := getSlotD hi d.sPtr + 1
  obtain ⟨hi2, hhi2Eq, hsz2', hg2⟩ := setSlot_opaque (v := ptr1) hOkP1 hhi1
  have hsz2 : hi2.size = hi.size := hsz2'.trans hsz1
  have hhi2 : hi2.size < USize.size := hsz2 ▸ hhi
  have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := hsz2.symm ▸ hns
  have hs1 : LocalSteps P (pc + 1) hi1 mem (pc + 1 + 1) hi2 mem :=
    .one hpc1 hmem hhi1 hc1 rfl ⟨hOkP1, hOkP1⟩
      (by dsimp only [vmStep0, VM.stepSafeAux, ptr1]
          rw [← getSlotD_eq hOkP1 hhi1, hp1Eq, u64_and_allOnes_eq, hhi2Eq])
  have hOkL2 := slotOk_of_lt hns2 hvp.loLt
  have hOkB2 := slotOk_of_lt hns2 hvp.byteLt
  have hb2Eq : getSlotD hi2 d.sByte = b.toUInt64 := by
    rw [hg2, lIte_ne hvp.bytePtr, hg1, lIte_eq]
  obtain ⟨hi3, hhi3Eq, hsz3', hg3⟩ := setSlot_opaque (v := b.toUInt64 &&& 0x7f) hOkL2 hhi2
  have hsz3 : hi3.size = hi.size := hsz3'.trans hsz2
  have hhi3 : hi3.size < USize.size := hsz3 ▸ hhi
  have hns3 : fn.numSlots.toNat * 8 ≤ hi3.size := hsz3.symm ▸ hns
  have hs2 : LocalSteps P (pc + 1 + 1) hi2 mem (pc + 1 + 1 + 1) hi3 mem :=
    .one hpc2 hmem hhi2 hc2 rfl ⟨hOkL2, hOkB2⟩
      (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq hOkB2 hhi2, hb2Eq, hhi3Eq])
  have hOkL3 := slotOk_of_lt hns3 hvp.loLt
  have hOkS3 := slotOk_of_lt hns3 hvp.shLt
  have hl3Eq : getSlotD hi3 d.sLo = b.toUInt64 &&& 0x7f := by rw [hg3, lIte_eq]
  have hs3Eq : getSlotD hi3 d.sSh = getSlotD hi d.sSh := by
    rw [hg3, lIte_ne hvp.loSh.symm, hg2, lIte_ne hvp.ptrSh.symm, hg1, lIte_ne hvp.byteSh.symm]
  let loSh := (b.toUInt64 &&& 0x7f) <<< getSlotD hi d.sSh
  obtain ⟨hi4, hhi4Eq, hsz4', hg4⟩ := setSlot_opaque (v := loSh) hOkL3 hhi3
  have hsz4 : hi4.size = hi.size := hsz4'.trans hsz3
  have hhi4 : hi4.size < USize.size := hsz4 ▸ hhi
  have hns4 : fn.numSlots.toNat * 8 ≤ hi4.size := hsz4.symm ▸ hns
  have hs3 : LocalSteps P (pc + 1 + 1 + 1) hi3 mem (pc + 1 + 1 + 1 + 1) hi4 mem :=
    .one hpc3 hmem hhi3 hc3 rfl ⟨hOkL3, hOkL3, hOkS3⟩
      (by dsimp only [vmStep0, VM.stepSafeAux, loSh]
          rw [← getSlotD_eq hOkL3 hhi3, ← getSlotD_eq hOkS3 hhi3, hl3Eq, hs3Eq,
            u64_and_allOnes_eq, show (64 : UInt8).toUInt64 = 64 from rfl, u64_shl_mod64, hhi4Eq])
  have hOkA4 := slotOk_of_lt hns4 hvp.accLt
  have hOkL4 := slotOk_of_lt hns4 hvp.loLt
  have ha4Eq : getSlotD hi4 d.sAcc = getSlotD hi d.sAcc := by
    rw [hg4, lIte_ne hvp.loAcc.symm, hg3, lIte_ne hvp.loAcc.symm,
      hg2, lIte_ne hvp.ptrAcc.symm, hg1, lIte_ne hvp.byteAcc.symm]
  have hl4Eq : getSlotD hi4 d.sLo = loSh := by rw [hg4, lIte_eq]
  let acc1 := getSlotD hi d.sAcc ||| loSh
  obtain ⟨hi5, hhi5Eq, hsz5', hg5⟩ := setSlot_opaque (v := acc1) hOkA4 hhi4
  have hsz5 : hi5.size = hi.size := hsz5'.trans hsz4
  have hs4 : LocalSteps P (pc + 1 + 1 + 1 + 1) hi4 mem (pc + 1 + 1 + 1 + 1 + 1) hi5 mem := by
    rcases h4or with h4 | h4
    · obtain ⟨hpc4, hc4⟩ := code_at_pc hcode hpc4E h4
      exact .one hpc4 hmem hhi4 hc4 rfl ⟨hOkA4, hOkA4, hOkL4⟩
        (by dsimp only [vmStep0, VM.stepSafeAux, acc1]
            rw [← getSlotD_eq hOkA4 hhi4, ← getSlotD_eq hOkL4 hhi4, ha4Eq, hl4Eq, hhi5Eq])
    · obtain ⟨hpc4, hc4⟩ := code_at_pc hcode hpc4E h4
      exact .one hpc4 hmem hhi4 hc4 rfl ⟨hOkA4, hOkL4, hOkA4⟩
        (by dsimp only [vmStep0, VM.stepSafeAux, acc1]
            rw [← getSlotD_eq hOkA4 hhi4, ← getSlotD_eq hOkL4 hhi4, ha4Eq, hl4Eq,
              UInt64.or_comm, hhi5Eq])
  refine ⟨pc + 1 + 1 + 1 + 1 + 1, hi5, hpc5E,
    .trans hs0 (.trans hs1 (.trans hs2 (.trans hs3 hs4))), hsz5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg5, lIte_ne hvp.ptrAcc, hg4, lIte_ne hvp.loPtr.symm, hg3, lIte_ne hvp.loPtr.symm,
      hg2, lIte_eq]
  · rw [hg5, lIte_eq]
  · rw [hg5, lIte_ne hvp.accSh.symm, hg4, lIte_ne hvp.loSh.symm, hs3Eq]
  · rw [hg5, lIte_ne hvp.endAcc, hg4, lIte_ne hvp.loEnd.symm, hg3, lIte_ne hvp.loEnd.symm,
      hg2, lIte_ne hvp.ptrEnd.symm, hg1, lIte_ne hvp.byteEnd.symm]
  · rw [hg5, lIte_ne hvp.byteAcc, hg4, lIte_ne hvp.loByte.symm, hg3, lIte_ne hvp.loByte.symm, hb2Eq]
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
  have hbd7 := (hcode (loopDoneOff + 7) hdoneLt).1
  have hpc1E : (pc + 1).toNat = fn.entry.toNat + (loopDoneOff + 1) := by
    rw [pc_add1_toNat hwf (by omega), hpc]; omega
  have hpc2E : (pc + 1 + 1).toNat = fn.entry.toNat + (loopDoneOff + 2) := by
    rw [pc_add1_toNat hwf (by omega), hpc1E]; omega
  have hpc3E : (pc + 1 + 1 + 1).toNat = fn.entry.toNat + (loopDoneOff + 3) := by
    rw [pc_add1_toNat hwf (by omega), hpc2E]; omega
  have hpc4E : (pc + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (loopDoneOff + 4) := by
    rw [pc_add1_toNat hwf (by omega), hpc3E]; omega
  have hpc5E : (pc + 1 + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (loopDoneOff + 5) := by
    rw [pc_add1_toNat hwf (by omega), hpc4E]; omega
  have hpc6E : (pc + 1 + 1 + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (loopDoneOff + 6) := by
    rw [pc_add1_toNat hwf (by omega), hpc5E]; omega
  have hpc7E : (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (loopDoneOff + 7) := by
    rw [pc_add1_toNat hwf (by omega), hpc6E]; omega
  obtain ⟨hpc0, hc0⟩ := code_at_pc hcode hpc h0
  obtain ⟨hpc1, hc1⟩ := code_at_pc hcode hpc1E h1
  obtain ⟨hpc2, hc2⟩ := code_at_pc hcode hpc2E h2
  obtain ⟨hpc3, hc3⟩ := code_at_pc hcode hpc3E h3
  obtain ⟨hpc4, hc4⟩ := code_at_pc hcode hpc4E h4
  obtain ⟨hpc5, hc5⟩ := code_at_pc hcode hpc5E h5
  have hOkB0 := slotOk_of_lt hns hvp.byteLt
  have hbitEq : ((Frame.get hi d.sByte hOkB0 hhi &&& 0x40) == 0) = ((b &&& 0x40) == 0) := by
    rw [← getSlotD_eq hOkB0 hhi, hbyte]
    exact u8_and_eq_zero_iff_u64 b 0x40
  dsimp only [applySleb128SignExt, withSlebExt]
  by_cases hb40 : ((b &&& 0x40) == 0) = true
  · simp only [hb40, ↓reduceIte]
    have hs0 : LocalSteps P pc hi mem tgt0.toUSize hi mem :=
      .one hpc0 hmem hhi hc0 rfl hOkB0
        (by dsimp only [vmStep0, VM.stepSafeAux]; rw [hbitEq, hb40]; simp)
    exact ⟨tgt0.toUSize, hi, by rw [UInt32.toNat_toUSize]; omega, hs0, rfl, rfl, rfl, rfl,
      fun _ _ => rfl⟩
  · simp only [hb40, Bool.false_eq_true, ↓reduceIte]
    have hs0 : LocalSteps P pc hi mem (pc + 1) hi mem :=
      .one hpc0 hmem hhi hc0 rfl hOkB0
        (by dsimp only [vmStep0, VM.stepSafeAux]; rw [hbitEq, Bool.eq_false_iff.mpr hb40]; simp)
    have hOkS0 := slotOk_of_lt hns hvp.shLt
    let sh1 := getSlotD hi d.sSh + 7
    obtain ⟨hi1, hhi1Eq, hsz1, hg1⟩ := setSlot_opaque (v := sh1) hOkS0 hhi
    have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
    have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := hsz1.symm ▸ hns
    have hs1 : LocalSteps P (pc + 1) hi mem (pc + 1 + 1) hi1 mem :=
      .one hpc1 hmem hhi hc1 rfl ⟨hOkS0, hOkS0⟩
        (by dsimp only [vmStep0, VM.stepSafeAux, sh1]
            rw [← getSlotD_eq hOkS0 hhi, u64_and_allOnes_eq, hhi1Eq])
    have hOkT1 := slotOk_of_lt hns1 hvp.tmpLt
    have hOkS1 := slotOk_of_lt hns1 hvp.shLt
    have hs1Eq : getSlotD hi1 d.sSh = sh1 := by rw [hg1, lIte_eq]
    let cVal := (decide (sh1 < 64)).toUInt64
    obtain ⟨hi2, hhi2Eq, hsz2', hg2⟩ := setSlot_opaque (v := cVal) hOkT1 hhi1
    have hsz2 : hi2.size = hi.size := hsz2'.trans hsz1
    have hhi2 : hi2.size < USize.size := hsz2 ▸ hhi
    have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := hsz2.symm ▸ hns
    have hs2 : LocalSteps P (pc + 1 + 1) hi1 mem (pc + 1 + 1 + 1) hi2 mem :=
      .one hpc2 hmem hhi1 hc2 rfl ⟨hOkT1, hOkS1⟩
        (by dsimp only [vmStep0, VM.stepSafeAux, cVal]
            rw [← getSlotD_eq hOkS1 hhi1, hs1Eq, vmEvalCmp_ult, hhi2Eq])
    have hOkT2 := slotOk_of_lt hns2 hvp.tmpLt
    have ht2Eq : getSlotD hi2 d.sTmp = cVal := by rw [hg2, lIte_eq]
    by_cases hlt64 : getSlotD hi d.sSh + 7 < 64
    · simp only [hlt64, ↓reduceIte]
      have hc1Eq : cVal = 1 := by simp only [cVal, sh1, hlt64, decide_true]; decide
      have hs3 : LocalSteps P (pc + 1 + 1 + 1) hi2 mem (pc + 1 + 1 + 1 + 1) hi2 mem :=
        .one hpc3 hmem hhi2 hc3 rfl hOkT2
          (by dsimp only [vmStep0, VM.stepSafeAux]
              rw [← getSlotD_eq hOkT2 hhi2, ht2Eq, hc1Eq]
              simp only [show ((1 : UInt64) == 0) = false by decide,
                Bool.false_eq_true, ↓reduceIte])
      have hOkL2 := slotOk_of_lt hns2 hvp.loLt
      obtain ⟨hi3, hhi3Eq, hsz3', hg3⟩ :=
        setSlot_opaque (v := (0xffffffffffffffff : UInt64)) hOkL2 hhi2
      have hsz3 : hi3.size = hi.size := hsz3'.trans hsz2
      have hhi3 : hi3.size < USize.size := hsz3 ▸ hhi
      have hns3 : fn.numSlots.toNat * 8 ≤ hi3.size := hsz3.symm ▸ hns
      have hs4 : LocalSteps P (pc + 1 + 1 + 1 + 1) hi2 mem (pc + 1 + 1 + 1 + 1 + 1) hi3 mem :=
        .one hpc4 hmem hhi2 hc4 rfl hOkL2 (by dsimp only [vmStep0, VM.stepSafeAux]; rw [hhi3Eq])
      have hOkL3 := slotOk_of_lt hns3 hvp.loLt
      have hOkS3 := slotOk_of_lt hns3 hvp.shLt
      have hl3Eq : getSlotD hi3 d.sLo = 0xffffffffffffffff := by rw [hg3, lIte_eq]
      have hs3Eq : getSlotD hi3 d.sSh = sh1 := by
        rw [hg3, lIte_ne hvp.loSh.symm, hg2, lIte_ne hvp.tmpSh.symm, hs1Eq]
      obtain ⟨hi4, hhi4Eq, hsz4', hg4⟩ :=
        setSlot_opaque (v := (0xffffffffffffffff : UInt64) <<< sh1) hOkL3 hhi3
      have hsz4 : hi4.size = hi.size := hsz4'.trans hsz3
      have hhi4 : hi4.size < USize.size := hsz4 ▸ hhi
      have hns4 : fn.numSlots.toNat * 8 ≤ hi4.size := hsz4.symm ▸ hns
      have hs5 : LocalSteps P (pc + 1 + 1 + 1 + 1 + 1) hi3 mem
          (pc + 1 + 1 + 1 + 1 + 1 + 1) hi4 mem :=
        .one hpc5 hmem hhi3 hc5 rfl ⟨hOkL3, hOkL3, hOkS3⟩
          (by dsimp only [vmStep0, VM.stepSafeAux]
              rw [← getSlotD_eq hOkL3 hhi3, ← getSlotD_eq hOkS3 hhi3, hl3Eq, hs3Eq,
                u64_and_allOnes_eq, show (64 : UInt8).toUInt64 = 64 from rfl,
                u64_shl_mod64, hhi4Eq])
      have hOkA4 := slotOk_of_lt hns4 hvp.accLt
      have hOkL4 := slotOk_of_lt hns4 hvp.loLt
      have ha4Eq : getSlotD hi4 d.sAcc = getSlotD hi d.sAcc := by
        rw [hg4, lIte_ne hvp.loAcc.symm, hg3, lIte_ne hvp.loAcc.symm,
          hg2, lIte_ne hvp.tmpAcc.symm, hg1, lIte_ne hvp.accSh]
      have hl4Eq : getSlotD hi4 d.sLo = 0xffffffffffffffff <<< sh1 := by rw [hg4, lIte_eq]
      obtain ⟨hi5, hhi5Eq, hsz5', hg5⟩ :=
        setSlot_opaque (v := getSlotD hi d.sAcc ||| (0xffffffffffffffff <<< sh1)) hOkA4 hhi4
      have hsz5 : hi5.size = hi.size := hsz5'.trans hsz4
      have hs6 : LocalSteps P (pc + 1 + 1 + 1 + 1 + 1 + 1) hi4 mem
          (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi5 mem := by
        rcases h6or with h6 | h6
        · obtain ⟨hpc6, hc6⟩ := code_at_pc hcode hpc6E h6
          exact .one hpc6 hmem hhi4 hc6 rfl ⟨hOkA4, hOkA4, hOkL4⟩
            (by dsimp only [vmStep0, VM.stepSafeAux]
                rw [← getSlotD_eq hOkA4 hhi4, ← getSlotD_eq hOkL4 hhi4, ha4Eq, hl4Eq, hhi5Eq])
        · obtain ⟨hpc6, hc6⟩ := code_at_pc hcode hpc6E h6
          exact .one hpc6 hmem hhi4 hc6 rfl ⟨hOkA4, hOkL4, hOkA4⟩
            (by dsimp only [vmStep0, VM.stepSafeAux]
                rw [← getSlotD_eq hOkA4 hhi4, ← getSlotD_eq hOkL4 hhi4, ha4Eq, hl4Eq,
                  UInt64.or_comm, hhi5Eq])
      refine ⟨pc + 1 + 1 + 1 + 1 + 1 + 1 + 1, hi5, hpc7E,
        .trans hs0 (.trans hs1 (.trans hs2 (.trans hs3 (.trans hs4 (.trans hs5 hs6))))), hsz5,
        ?_, ?_, ?_, ?_⟩
      · rw [hg5, lIte_ne hvp.ptrAcc, hg4, lIte_ne hvp.loPtr.symm, hg3, lIte_ne hvp.loPtr.symm,
          hg2, lIte_ne hvp.tmpPtr.symm, hg1, lIte_ne hvp.ptrSh]
      · rw [hg5, lIte_eq]
      · rw [hg5, lIte_ne hvp.accSh.symm, hg4, lIte_ne hvp.loSh.symm, hs3Eq]
      · intro s ⟨_, h2, h3, _, h5, h6⟩
        rw [hg5, lIte_ne h2, hg4, lIte_ne h5, hg3, lIte_ne h5, hg2, lIte_ne h6, hg1, lIte_ne h3]
    · simp only [hlt64, ↓reduceIte]
      have hc0Eq : cVal = 0 := by simp only [cVal, sh1, hlt64, decide_false]; decide
      have hs3 : LocalSteps P (pc + 1 + 1 + 1) hi2 mem tgt1.toUSize hi2 mem :=
        .one hpc3 hmem hhi2 hc3 rfl hOkT2
          (by dsimp only [vmStep0, VM.stepSafeAux]
              rw [← getSlotD_eq hOkT2 hhi2, ht2Eq, hc0Eq]
              simp only [beq_self_eq_true, ↓reduceIte])
      refine ⟨tgt1.toUSize, hi2, by rw [UInt32.toNat_toUSize]; omega,
        .trans hs0 (.trans hs1 (.trans hs2 hs3)), hsz2, ?_, ?_, ?_, ?_⟩
      · rw [hg2, lIte_ne hvp.tmpPtr.symm, hg1, lIte_ne hvp.ptrSh]
      · rw [hg2, lIte_ne hvp.tmpAcc.symm, hg1, lIte_ne hvp.accSh]
      · rw [hg2, lIte_ne hvp.tmpSh.symm, hs1Eq]
      · intro s ⟨_, _, h3, _, _, h6⟩
        rw [hg2, lIte_ne h6, hg1, lIte_ne h3]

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
  have hldr : d.headerOff + 5 < slice.size := by
    have := hrs.loopDoneLt; have := hrs.loopDoneEq; omega
  obtain ⟨pc5, hi5, hpc5, hsCore, hsz5, hP5, hA5, hS5, hE5, hB5, hU5⟩ :=
    exec_leb128Core hwf hcode hns hhi hmem hvp hrs.core hpc hldr hptrIn
  have hhi5 : hi5.size < USize.size := hsz5 ▸ hhi
  have hns5 : fn.numSlots.toNat * 8 ≤ hi5.size := hsz5.symm ▸ hns
  obtain ⟨contPc, hjt, hcle, hcsub⟩ := hrs.jtst
  obtain ⟨hpc5Lt, hc5⟩ := code_at_pc hcode hpc5 hjt
  have hOkB5 := slotOk_of_lt hns5 hvp.byteLt
  have hbit80 : ((Frame.get hi5 d.sByte hOkB5 hhi5 &&& 0x80) == 0) =
      (((mem[(getSlotD hi d.sPtr).toNat]'hptrIn) &&& 0x80) == 0) := by
    rw [← getSlotD_eq hOkB5 hhi5, hB5]; exact u8_and_eq_zero_iff_u64 _ 0x80
  dsimp only
  by_cases hb80 : (((mem[(getSlotD hi d.sPtr).toNat]'hptrIn) &&& 0x80) == 0) = true
  · simp only [hb80, ↓reduceIte]
    have hbdL := (hcode loopDoneOff hrs.loopDoneLt).1
    have hpc6E : (pc5 + 1).toNat = fn.entry.toNat + loopDoneOff := by
      rw [pc_add1_toNat hwf (by have := hrs.loopDoneEq; omega), hpc5, hrs.loopDoneEq]; omega
    have hs5 : LocalSteps P pc5 hi5 mem (pc5 + 1) hi5 mem :=
      .one hpc5Lt hmem hhi5 hc5 rfl hOkB5
        (by dsimp only [vmStep0, VM.stepSafeAux]
            have hne : ((Frame.get hi5 d.sByte hOkB5 hhi5 &&& 0x80) != 0) = false := by
              simp [bne, hbit80, hb80]
            simp [hne])
    exact ⟨pc5 + 1, hi5, hpc6E, .trans hsCore hs5, hsz5, hP5, hA5, hS5, hB5, hU5⟩
  · simp only [hb80, Bool.false_eq_true, ↓reduceIte]
    have hs5 : LocalSteps P pc5 hi5 mem contPc.toUSize hi5 mem :=
      .one hpc5Lt hmem hhi5 hc5 rfl hOkB5
        (by dsimp only [vmStep0, VM.stepSafeAux]
            have hne : ((Frame.get hi5 d.sByte hOkB5 hhi5 &&& 0x80) != 0) = true := by
              simp [bne, hbit80, Bool.eq_false_iff.mpr hb80]
            simp [hne])
    have hbdC := (hcode (d.contOff + 4) hrs.contEndLt).1
    have hpcC0 : contPc.toUSize.toNat = fn.entry.toNat + d.contOff := by
      rw [UInt32.toNat_toUSize]; omega
    have hpcC1 : (contPc.toUSize + 1).toNat = fn.entry.toNat + (d.contOff + 1) := by
      rw [pc_add1_toNat hwf (by omega), hpcC0]; omega
    have hpcC2 : (contPc.toUSize + 1 + 1).toNat = fn.entry.toNat + (d.contOff + 2) := by
      rw [pc_add1_toNat hwf (by omega), hpcC1]; omega
    obtain ⟨hpcC0Lt, hcC0⟩ := code_at_pc hcode hpcC0 hrs.addSh
    obtain ⟨hpcC1Lt, hcC1⟩ := code_at_pc hcode hpcC1 hrs.cmpSh
    obtain ⟨failPc0, hjeqF, hfle, hfsub⟩ := hrs.jeqFail
    obtain ⟨hpcC2Lt, hcC2⟩ := code_at_pc hcode hpcC2 hjeqF
    have hOkS5 := slotOk_of_lt hns5 hvp.shLt
    let sh1 := getSlotD hi d.sSh + 7
    obtain ⟨hi6, hhi6Eq, hsz6', hg6⟩ := setSlot_opaque (v := sh1) hOkS5 hhi5
    have hsz6 : hi6.size = hi.size := hsz6'.trans hsz5
    have hhi6 : hi6.size < USize.size := hsz6 ▸ hhi
    have hns6 : fn.numSlots.toNat * 8 ≤ hi6.size := hsz6.symm ▸ hns
    have hsC0 : LocalSteps P contPc.toUSize hi5 mem (contPc.toUSize + 1) hi6 mem :=
      .one hpcC0Lt hmem hhi5 hcC0 rfl ⟨hOkS5, hOkS5⟩
        (by dsimp only [vmStep0, VM.stepSafeAux, sh1]
            rw [← getSlotD_eq hOkS5 hhi5, hS5, u64_and_allOnes_eq, hhi6Eq])
    have hOkT6 := slotOk_of_lt hns6 hvp.tmpLt
    have hOkS6 := slotOk_of_lt hns6 hvp.shLt
    have hS6Eq : getSlotD hi6 d.sSh = sh1 := by rw [hg6, lIte_eq]
    let cVal := (decide (sh1 < d.maxShift)).toUInt64
    obtain ⟨hi7, hhi7Eq, hsz7', hg7⟩ := setSlot_opaque (v := cVal) hOkT6 hhi6
    have hsz7 : hi7.size = hi.size := hsz7'.trans hsz6
    have hhi7 : hi7.size < USize.size := hsz7 ▸ hhi
    have hns7 : fn.numSlots.toNat * 8 ≤ hi7.size := hsz7.symm ▸ hns
    have hsC1 : LocalSteps P (contPc.toUSize + 1) hi6 mem (contPc.toUSize + 1 + 1) hi7 mem :=
      .one hpcC1Lt hmem hhi6 hcC1 rfl ⟨hOkT6, hOkS6⟩
        (by dsimp only [vmStep0, VM.stepSafeAux, cVal]
            rw [← getSlotD_eq hOkS6 hhi6, hS6Eq, vmEvalCmp_ult, hhi7Eq])
    have hOkT7 := slotOk_of_lt hns7 hvp.tmpLt
    have hT7Eq : getSlotD hi7 d.sTmp = cVal := by rw [hg7, lIte_eq]
    have hP7 : getSlotD hi7 d.sPtr = getSlotD hi d.sPtr + 1 := by
      rw [hg7, lIte_ne hvp.tmpPtr.symm, hg6, lIte_ne hvp.ptrSh, hP5]
    have hE7 : getSlotD hi7 d.sEnd = getSlotD hi d.sEnd := by
      rw [hg7, lIte_ne hvp.tmpEnd.symm, hg6, lIte_ne hvp.endSh, hE5]
    have hA7 : getSlotD hi7 d.sAcc =
        getSlotD hi d.sAcc |||
          (((mem[(getSlotD hi d.sPtr).toNat]'hptrIn).toUInt64 &&& 0x7f) <<<
            getSlotD hi d.sSh) := by
      rw [hg7, lIte_ne hvp.tmpAcc.symm, hg6, lIte_ne hvp.accSh, hA5]
    have hS7 : getSlotD hi7 d.sSh = sh1 := by rw [hg7, lIte_ne hvp.tmpSh.symm, hS6Eq]
    have hU7 : ∀ s, LebUntouched d s → getSlotD hi7 s = getSlotD hi s := by
      intro s hu; rw [hg7, lIte_ne hu.2.2.2.2.2, hg6, lIte_ne hu.2.2.1, hU5 s hu]
    have hpre := LocalSteps.trans hsCore (.trans hs5 (.trans hsC0 hsC1))
    by_cases hltMax : getSlotD hi d.sSh + 7 < d.maxShift
    · simp only [hltMax, ↓reduceIte]
      have hc1Eq : cVal = 1 := by simp only [cVal, sh1, hltMax, decide_true]; decide
      have hpcC3 : (contPc.toUSize + 1 + 1 + 1).toNat = fn.entry.toNat + (d.contOff + 3) := by
        rw [pc_add1_toNat hwf (by omega), hpcC2]; omega
      have hsC2 : LocalSteps P (contPc.toUSize + 1 + 1) hi7 mem
          (contPc.toUSize + 1 + 1 + 1) hi7 mem :=
        .one hpcC2Lt hmem hhi7 hcC2 rfl hOkT7
          (by dsimp only [vmStep0, VM.stepSafeAux]
              rw [← getSlotD_eq hOkT7 hhi7, hT7Eq, hc1Eq]
              simp only [show ((1 : UInt64) == 0) = false by decide,
                Bool.false_eq_true, ↓reduceIte])
      exact ⟨contPc.toUSize + 1 + 1 + 1, hi7, hpcC3, .trans hpre hsC2, hsz7,
        hP7, hE7, hA7, hS7, hU7⟩
    · simp only [hltMax, ↓reduceIte]
      have hc0Eq : cVal = 0 := by simp only [cVal, sh1, hltMax, decide_false]; decide
      have hsC2 : LocalSteps P (contPc.toUSize + 1 + 1) hi7 mem failPc0.toUSize hi7 mem :=
        .one hpcC2Lt hmem hhi7 hcC2 rfl hOkT7
          (by dsimp only [vmStep0, VM.stepSafeAux]
              rw [← getSlotD_eq hOkT7 hhi7, hT7Eq, hc0Eq]
              simp only [beq_self_eq_true, ↓reduceIte])
      exact ⟨failPc0.toUSize, hi7, by rw [UInt32.toNat_toUSize]; omega, .trans hpre hsC2, hsz7,
        hP7, hA7, hS7, hU7⟩

/-! ## 3. Loop Soundness (Unrotated & Rotated) -/

private theorem lScanLeb128Cont_zero {mem : ByteArray} {ptr endPtr acc sh maxShift : UInt64}
    {ptrCmpGe : Bool} {r : Leb128Result}
    (h : scanLeb128Cont mem ptr endPtr acc sh maxShift ptrCmpGe 0 = some r) : False := by
  unfold scanLeb128Cont at h; split at h
  · unfold scanLeb128ContUSize at h
    have hz : USize.ofNat 0 = 0 := USize.toNat_inj.mp (by rw [USize.toNat_ofNat']; simp)
    rw [hz] at h; simp only [beq_self_eq_true, ↓reduceDIte] at h; cases h
  · unfold scanLeb128ContLarge at h; cases h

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
  have hbd9 := (hcode (d.headerOff + 9) hus.hdrEndLt).1
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; exact False.elim (lScanLeb128Cont_zero h)
  | succ rem' ih =>
    intro pc hi r hns hhi hpc hscan
    rw [scanLeb128Cont_succ] at hscan
    obtain ⟨pc1, hpc1, hs0⟩ := exec_ptrEndBranch hwf hcode hns hhi hmem hus.endBr
      hvp.ptrLt hvp.endLt hpc (by have := hus.hdrEndLt; omega)
    by_cases hend : leb128AtEnd d.ptrCmpGe (getSlotD hi d.sPtr) (getSlotD hi d.sEnd) = true
    · simp only [hend, ↓reduceIte, Option.some.injEq] at hscan hpc1; subst hscan
      exact ⟨pc1, hi, hpc1, hs0, rfl, rfl, rfl, rfl, (fun h => by cases h), fun _ _ => rfl⟩
    · simp only [hend, Bool.false_eq_true, ↓reduceIte] at hscan hpc1
      split at hscan; rotate_left; cases hscan; rename_i hptrIn
      obtain ⟨pc6, hi6, hpc6, hsCore, hsz6, hP6, hA6, hS6, hE6, hB6, hU6⟩ :=
        exec_leb128Core hwf hcode hns hhi hmem hvp hus.core hpc1
          (by have := hus.hdrEndLt; omega) hptrIn
      have hhi6 : hi6.size < USize.size := hsz6 ▸ hhi
      have hns6 : fn.numSlots.toNat * 8 ≤ hi6.size := hsz6.symm ▸ hns
      obtain ⟨donePc, hjn, hdle, hdsub⟩ := hus.jntst
      obtain ⟨hpc6Lt, hc6⟩ := code_at_pc hcode hpc6 hjn
      have hOkB6 := slotOk_of_lt hns6 hvp.byteLt
      have hbit80 : ((Frame.get hi6 d.sByte hOkB6 hhi6 &&& 0x80) == 0) =
          (((mem[(getSlotD hi d.sPtr).toNat]'hptrIn) &&& 0x80) == 0) := by
        rw [← getSlotD_eq hOkB6 hhi6, hB6]; exact u8_and_eq_zero_iff_u64 _ 0x80
      by_cases hb80 : (((mem[(getSlotD hi d.sPtr).toNat]'hptrIn) &&& 0x80) == 0) = true
      · simp only [hb80, ↓reduceIte, Option.some.injEq] at hscan; subst hscan
        have hs6 : LocalSteps P pc6 hi6 mem donePc.toUSize hi6 mem :=
          .one hpc6Lt hmem hhi6 hc6 rfl hOkB6
            (by dsimp only [vmStep0, VM.stepSafeAux]; rw [hbit80, hb80]; simp)
        exact ⟨donePc.toUSize, hi6, by dsimp only; rw [UInt32.toNat_toUSize]; omega,
          .trans hs0 (.trans hsCore hs6), hsz6, hP6, hA6, hS6, (fun _ => hB6), hU6⟩
      · simp only [hb80, Bool.false_eq_true, ↓reduceIte] at hscan
        have hpc7E : (pc6 + 1).toNat = fn.entry.toNat + (d.headerOff + 7) := by
          rw [pc_add1_toNat hwf (by omega), hpc6]; omega
        have hs6 : LocalSteps P pc6 hi6 mem (pc6 + 1) hi6 mem :=
          .one hpc6Lt hmem hhi6 hc6 rfl hOkB6
            (by dsimp only [vmStep0, VM.stepSafeAux]; rw [hbit80, Bool.eq_false_iff.mpr hb80]; simp)
        obtain ⟨hpc7Lt, hc7⟩ := code_at_pc hcode hpc7E hus.addSh
        have hOkS6 := slotOk_of_lt hns6 hvp.shLt
        let sh1 := getSlotD hi d.sSh + 7
        obtain ⟨hi7, hhi7Eq, hsz7', hg7⟩ := setSlot_opaque (v := sh1) hOkS6 hhi6
        have hsz7 : hi7.size = hi.size := hsz7'.trans hsz6
        have hhi7 : hi7.size < USize.size := hsz7 ▸ hhi
        have hns7 : fn.numSlots.toNat * 8 ≤ hi7.size := hsz7.symm ▸ hns
        have hpc8E : (pc6 + 1 + 1).toNat = fn.entry.toNat + (d.headerOff + 8) := by
          rw [pc_add1_toNat hwf (by omega), hpc7E]; omega
        have hs7 : LocalSteps P (pc6 + 1) hi6 mem (pc6 + 1 + 1) hi7 mem :=
          .one hpc7Lt hmem hhi6 hc7 rfl ⟨hOkS6, hOkS6⟩
            (by dsimp only [vmStep0, VM.stepSafeAux, sh1]
                rw [← getSlotD_eq hOkS6 hhi6, hS6, u64_and_allOnes_eq, hhi7Eq])
        obtain ⟨hpc8Lt, hc8⟩ := code_at_pc hcode hpc8E hus.cmpSh
        have hOkT7 := slotOk_of_lt hns7 hvp.tmpLt
        have hOkS7 := slotOk_of_lt hns7 hvp.shLt
        have hS7Eq : getSlotD hi7 d.sSh = sh1 := by rw [hg7, lIte_eq]
        let cVal := (decide (sh1 < d.maxShift)).toUInt64
        obtain ⟨hi8, hhi8Eq, hsz8', hg8⟩ := setSlot_opaque (v := cVal) hOkT7 hhi7
        have hsz8 : hi8.size = hi.size := hsz8'.trans hsz7
        have hhi8 : hi8.size < USize.size := hsz8 ▸ hhi
        have hns8 : fn.numSlots.toNat * 8 ≤ hi8.size := hsz8.symm ▸ hns
        have hpc9E : (pc6 + 1 + 1 + 1).toNat = fn.entry.toNat + (d.headerOff + 9) := by
          rw [pc_add1_toNat hwf (by omega), hpc8E]; omega
        have hs8 : LocalSteps P (pc6 + 1 + 1) hi7 mem (pc6 + 1 + 1 + 1) hi8 mem :=
          .one hpc8Lt hmem hhi7 hc8 rfl ⟨hOkT7, hOkS7⟩
            (by dsimp only [vmStep0, VM.stepSafeAux, cVal]
                rw [← getSlotD_eq hOkS7 hhi7, hS7Eq, vmEvalCmp_ult, hhi8Eq])
        obtain ⟨backPc, hjnz, hble, hbsub⟩ := hus.jnzBack
        obtain ⟨hpc9Lt, hc9⟩ := code_at_pc hcode hpc9E hjnz
        have hOkT8 := slotOk_of_lt hns8 hvp.tmpLt
        have hT8Eq : getSlotD hi8 d.sTmp = cVal := by rw [hg8, lIte_eq]
        have hP8 : getSlotD hi8 d.sPtr = getSlotD hi d.sPtr + 1 := by
          rw [hg8, lIte_ne hvp.tmpPtr.symm, hg7, lIte_ne hvp.ptrSh, hP6]
        have hE8 : getSlotD hi8 d.sEnd = getSlotD hi d.sEnd := by
          rw [hg8, lIte_ne hvp.tmpEnd.symm, hg7, lIte_ne hvp.endSh, hE6]
        have hA8 : getSlotD hi8 d.sAcc =
            getSlotD hi d.sAcc |||
              (((mem[(getSlotD hi d.sPtr).toNat]'hptrIn).toUInt64 &&& 0x7f) <<<
                getSlotD hi d.sSh) := by
          rw [hg8, lIte_ne hvp.tmpAcc.symm, hg7, lIte_ne hvp.accSh, hA6]
        have hS8 : getSlotD hi8 d.sSh = sh1 := by rw [hg8, lIte_ne hvp.tmpSh.symm, hS7Eq]
        have hU8 : ∀ s, LebUntouched d s → getSlotD hi8 s = getSlotD hi s := by
          intro s hu; rw [hg8, lIte_ne hu.2.2.2.2.2, hg7, lIte_ne hu.2.2.1, hU6 s hu]
        by_cases hltMax : getSlotD hi d.sSh + 7 < d.maxShift
        · simp only [hltMax, ↓reduceIte] at hscan
          have hc1Eq : cVal = 1 := by simp only [cVal, sh1, hltMax, decide_true]; decide
          have hs9 : LocalSteps P (pc6 + 1 + 1 + 1) hi8 mem backPc.toUSize hi8 mem :=
            .one hpc9Lt hmem hhi8 hc9 rfl hOkT8
              (by dsimp only [vmStep0, VM.stepSafeAux]
                  rw [← getSlotD_eq hOkT8 hhi8, hT8Eq, hc1Eq]
                  simp only [show ((1 : UInt64) != 0) = true by decide, ↓reduceIte])
          have hscan' : scanLeb128Cont mem (getSlotD hi8 d.sPtr) (getSlotD hi8 d.sEnd)
              (getSlotD hi8 d.sAcc) (getSlotD hi8 d.sSh) d.maxShift d.ptrCmpGe rem' = some r := by
            rw [hP8, hE8, hA8, hS8]; exact hscan
          obtain ⟨pcEnd, hiEnd, hpcE, hsRest, hszE, hPE, hAE, hSE, hBE, hUE⟩ :=
            ih backPc.toUSize hi8 r hns8 hhi8 (by rw [UInt32.toNat_toUSize]; omega) hscan'
          exact ⟨pcEnd, hiEnd, hpcE,
            .trans hs0 (.trans hsCore (.trans hs6 (.trans hs7 (.trans hs8 (.trans hs9 hsRest))))),
            hszE.trans hsz8, hPE, hAE, hSE, hBE, fun s hu => (hUE s hu).trans (hU8 s hu)⟩
        · simp only [hltMax, ↓reduceIte, Option.some.injEq] at hscan; subst hscan
          have hc0Eq : cVal = 0 := by simp only [cVal, sh1, hltMax, decide_false]; decide
          have hpc10Lt : (pc6 + 1 + 1 + 1).toNat + 1 < P.code.size := by
            rcases hus.ovFail with h10 | ⟨_, h10, _, _⟩
            · have := (hcode d.failOff hus.failLt).1; omega
            · obtain ⟨hlt10, _⟩ := code_at hcode h10; omega
          have hpc10E : (pc6 + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (d.headerOff + 10) := by
            rw [pc_add1_toNat hwf hpc10Lt, hpc9E]; omega
          have hs9 : LocalSteps P (pc6 + 1 + 1 + 1) hi8 mem (pc6 + 1 + 1 + 1 + 1) hi8 mem :=
            .one hpc9Lt hmem hhi8 hc9 rfl hOkT8
              (by dsimp only [vmStep0, VM.stepSafeAux]
                  rw [← getSlotD_eq hOkT8 hhi8, hT8Eq, hc0Eq]
                  simp only [show ((0 : UInt64) != 0) = false by decide,
                    Bool.false_eq_true, ↓reduceIte])
          have hpre :=
            LocalSteps.trans hs0 (.trans hsCore (.trans hs6 (.trans hs7 (.trans hs8 hs9))))
          rcases hus.ovFail with h10 | ⟨ovPc, h10, hovLe, hovSub⟩
          · exact ⟨pc6 + 1 + 1 + 1 + 1, hi8, by dsimp only; omega, hpre, hsz8, hP8, hA8, hS8,
              (fun h => by cases h), hU8⟩
          · obtain ⟨hpc10Lt', hc10⟩ := code_at_pc hcode hpc10E h10
            have hs10 : LocalSteps P (pc6 + 1 + 1 + 1 + 1) hi8 mem ovPc.toUSize hi8 mem :=
              .one hpc10Lt' hmem hhi8 hc10 rfl trivial rfl
            exact ⟨ovPc.toUSize, hi8, by dsimp only; rw [UInt32.toNat_toUSize]; omega,
              .trans hpre hs10, hsz8, hP8, hA8, hS8, (fun h => by cases h), hU8⟩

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
      hvp.ptrLt hvp.endLt hpc (by have := hrs.contEndLt; omega)
    by_cases hend : leb128AtEnd d.ptrCmpGe (getSlotD hi d.sPtr) (getSlotD hi d.sEnd) = true
    · simp only [hend, ↓reduceIte, Option.some.injEq] at hscan hpc4; subst hscan
      exact ⟨pc4, hi, hpc4, hsEnd, rfl, rfl, rfl, rfl, (fun h => by cases h), fun _ _ => rfl⟩
    · simp only [hend, Bool.false_eq_true, ↓reduceIte] at hscan hpc4
      split at hscan; rotate_left; cases hscan; rename_i hptrIn
      obtain ⟨backPc, hjmp, hble, hbsub⟩ := hrs.jmpBack
      obtain ⟨hpc4Lt, hcJmp⟩ := code_at_pc hcode hpc4 hjmp
      have hsJmp : LocalSteps P pc4 hi mem backPc.toUSize hi mem :=
        .one hpc4Lt hmem hhi hcJmp rfl trivial rfl
      have hstep := exec_rot_byte_and_cont (pc := backPc.toUSize) hwf hcode hns hhi hmem hvp hrs
        (by rw [UInt32.toNat_toUSize]; omega) hptrIn
      dsimp only at hstep
      by_cases hb80 : (((mem[(getSlotD hi d.sPtr).toNat]'hptrIn) &&& 0x80) == 0) = true
      · simp only [hb80, ↓reduceIte, Option.some.injEq] at hscan hstep; subst hscan
        obtain ⟨pcD, hiD, hpcD, hsD, hszD, hPD, hAD, hSD, hBD, hUD⟩ := hstep
        exact ⟨pcD, hiD, hpcD, .trans hsEnd (.trans hsJmp hsD), hszD, hPD, hAD, hSD,
          (fun _ => hBD), hUD⟩
      · simp only [hb80, Bool.false_eq_true, ↓reduceIte] at hscan hstep
        by_cases hltMax : getSlotD hi d.sSh + 7 < d.maxShift
        · simp only [hltMax, ↓reduceIte] at hscan hstep
          obtain ⟨pcC, hiC, hpcC, hsC, hszC, hPC, hEC, hAC, hSC, hUC⟩ := hstep
          rw [← hPC, ← hEC, ← hAC, ← hSC] at hscan
          obtain ⟨pcE, hiE, hpcE, hsRest, hszE, hPE, hAE, hSE, hBE, hUE⟩ :=
            ih pcC hiC r (hszC.symm ▸ hns) (hszC ▸ hhi) hpcC hscan
          exact ⟨pcE, hiE, hpcE, .trans hsEnd (.trans hsJmp (.trans hsC hsRest)),
            hszE.trans hszC, hPE, hAE, hSE, hBE, fun s hu => (hUE s hu).trans (hUC s hu)⟩
        · simp only [hltMax, ↓reduceIte, Option.some.injEq] at hscan hstep; subst hscan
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
  have hbd2 := (hcode (hdr + 2) hnext).1
  have hpc1E : (pc + 1).toNat = fn.entry.toNat + (hdr + 1) := by
    rw [pc_add1_toNat hwf (by omega), hpc]; omega
  have hpc2E : (pc + 1 + 1).toNat = fn.entry.toNat + (hdr + 2) := by
    rw [pc_add1_toNat hwf (by omega), hpc1E]; omega
  obtain ⟨hpc0, hc0⟩ := code_at_pc hcode hpc h0
  obtain ⟨hpc1, hc1⟩ := code_at_pc hcode hpc1E h1
  have hs1Lt : s1.toNat < fn.numSlots.toNat := by
    rcases hslots with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hvp.shLt; exact hvp.accLt
  have hs2Lt : s2.toNat < fn.numSlots.toNat := by
    rcases hslots with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hvp.accLt; exact hvp.shLt
  have hOk1 := slotOk_of_lt hns hs1Lt
  obtain ⟨hi1, hhi1Eq, hsz1, hg1⟩ := setSlot_opaque (v := 0) hOk1 hhi
  have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
  have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := hsz1.symm ▸ hns
  have hs0 : LocalSteps P pc hi mem (pc + 1) hi1 mem :=
    .one hpc0 hmem hhi hc0 rfl hOk1 (by dsimp only [vmStep0, VM.stepSafeAux]; rw [hhi1Eq])
  have hOk2 := slotOk_of_lt hns1 hs2Lt
  obtain ⟨hi2, hhi2Eq, hsz2', hg2⟩ := setSlot_opaque (v := 0) hOk2 hhi1
  have hsz2 : hi2.size = hi.size := hsz2'.trans hsz1
  have hs1 : LocalSteps P (pc + 1) hi1 mem (pc + 1 + 1) hi2 mem :=
    .one hpc1 hmem hhi1 hc1 rfl hOk2 (by dsimp only [vmStep0, VM.stepSafeAux]; rw [hhi2Eq])
  refine ⟨pc + 1 + 1, hi2, hpc2E, .trans hs0 hs1, hsz2, ?_, ?_, ?_⟩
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
  rw [execLeb128KernelHi_eq_spec] at hrun
  split at hrun; rotate_left; cases hrun; rename_i hmem
  split at hrun; rotate_left; cases hrun; rename_i hPtr
  split at hrun; rotate_left; cases hrun; rename_i hEnd
  split at hrun; rotate_left; cases hrun; rename_i hAcc
  split at hrun; rotate_left; cases hrun; rename_i hSh
  dsimp only at hrun
  have hgetP := getSlotD_eq hPtr hhi; have hgetE := getSlotD_eq hEnd hhi
  have hgetA := getSlotD_eq hAcc hhi; have hgetS := getSlotD_eq hSh hhi
  let acc0 := if d.zeroInit then 0 else Frame.get hi d.sAcc hAcc hhi
  let sh0 := if d.zeroInit then 0 else Frame.get hi d.sSh hSh hhi
  have hres : ∃ r0 r,
      scanLeb128U64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
        acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated = some r0 ∧
      r = (if d.signExt then applySleb128SignExt r0 else r0) ∧
      (if d.signExt then
        scanLeb128I64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
          acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated
      else
        scanLeb128U64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
          acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated) = some r := by
    cases hse : d.signExt with
    | false =>
      try rw [hse] at hrun
      cases hs : scanLeb128U64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
          acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated with
      | none =>
        have hs' : scanLeb128U64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
            (if d.zeroInit then 0 else Frame.get hi d.sAcc hAcc hhi)
            (if d.zeroInit then 0 else Frame.get hi d.sSh hSh hhi)
            d.maxShift d.ptrCmpGe d.isRotated = none := hs
        rw [if_false_eq Bool.false_ne_true, hs'] at hrun; cases hrun
      | some r0 => exact ⟨r0, r0, rfl, rfl, rfl⟩
    | true =>
      try rw [hse] at hrun
      cases hs : scanLeb128U64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
          acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated with
      | none =>
        have hs' : scanLeb128U64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
            (if d.zeroInit then 0 else Frame.get hi d.sAcc hAcc hhi)
            (if d.zeroInit then 0 else Frame.get hi d.sSh hSh hhi)
            d.maxShift d.ptrCmpGe d.isRotated = none := hs
        rw [if_true_eq (rfl : true = true)] at hrun
        unfold scanLeb128I64 at hrun; rw [hs'] at hrun; cases hrun
      | some r0 =>
        refine ⟨r0, applySleb128SignExt r0, rfl, rfl, ?_⟩
        change scanLeb128I64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
          acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated = some (applySleb128SignExt r0)
        unfold scanLeb128I64; rw [hs]
  obtain ⟨r0, r, hs0, hrEq, hsAll⟩ := hres
  rw [hsAll] at hrun
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun
  obtain ⟨hex, hhi'Eq⟩ := hrun
  have hsz3 : hi'.size = hi.size := by
    rw [← hhi'Eq]
    exact (Frame.set_size _ _ _ _ _).trans
      ((Frame.set_size _ _ _ _ _).trans (Frame.set_size _ _ _ _ _))
  subst hhi'Eq
  refine ⟨hmem, hsz3, r0, r, by rw [hgetP, hgetE, hgetA, hgetS]; exact hs0, hrEq, hex.symm,
    ?_, ?_, ?_, ?_⟩
  · exact (getSlotD_set_ne _ _ hvp.ptrSh).trans
      ((getSlotD_set_ne _ _ hvp.ptrAcc).trans (getSlotD_set_same _ _))
  · exact (getSlotD_set_ne _ _ hvp.accSh).trans (getSlotD_set_same _ _)
  · exact getSlotD_set_same _ _
  · intro s h1 h2 h3
    exact (getSlotD_set_ne _ _ h3).trans
      ((getSlotD_set_ne _ _ h2).trans (getSlotD_set_ne _ _ h1))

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
    split at hscan0; rotate_left; cases hscan0
    rcases hcases with ⟨hrotF, hus⟩ | ⟨hrotT, hrs⟩
    · have hcont11 : scanLeb128Cont mem (getSlotD hi desc.sPtr) (getSlotD hi desc.sEnd)
          (getSlotD hi desc.sAcc) (getSlotD hi desc.sSh) desc.maxShift desc.ptrCmpGe 11 =
          some r0 := by
        rw [scanLeb128Cont_succ]; simpa [hrotF] using hscan0
      exact unrot_cont_sound hwf hcode hmem hvp hus 11 pc hi r0 hns hhi hpc hcont11
    · simp only [hrotT, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hscan0
      split at hscan0; rotate_left; cases hscan0; rename_i hptrIn
      have hstep := exec_rot_byte_and_cont hwf hcode hns hhi hmem hvp hrs hpc hptrIn
      dsimp only at hstep
      by_cases hb80 : (((mem[(getSlotD hi desc.sPtr).toNat]'hptrIn) &&& 0x80) == 0) = true
      · simp only [hb80, ↓reduceIte, Option.some.injEq] at hscan0 hstep; subst hscan0
        obtain ⟨pcD, hiD, hpcD, hsD, hszD, hPD, hAD, hSD, hBD, hUD⟩ := hstep
        exact ⟨pcD, hiD, hpcD, hsD, hszD, hPD, hAD, hSD, (fun _ => hBD), hUD⟩
      · simp only [hb80, Bool.false_eq_true, ↓reduceIte] at hscan0 hstep
        by_cases hltMax : getSlotD hi desc.sSh + 7 < desc.maxShift
        · simp only [hltMax, ↓reduceIte] at hscan0 hstep
          obtain ⟨pcC, hiC, hpcC, hsC, hszC, hPC, hEC, hAC, hSC, hUC⟩ := hstep
          rw [← hPC, ← hEC, ← hAC, ← hSC] at hscan0
          obtain ⟨pcE, hiE, hpcE, hsRest, hszE, hPE, hAE, hSE, hBE, hUE⟩ :=
            rot_cont_sound hwf hcode hmem hvp hrs 10 pcC hiC r0
              (hszC.symm ▸ hns) (hszC ▸ hhi) hpcC hscan0
          exact ⟨pcE, hiE, hpcE, .trans hsC hsRest, hszE.trans hszC, hPE, hAE, hSE, hBE,
            fun s hu => (hUE s hu).trans (hUC s hu)⟩
        · simp only [hltMax, ↓reduceIte, Option.some.injEq] at hscan0 hstep; subst hscan0
          obtain ⟨pcF, hiF, hpcF, hsF, hszF, hPF, hAF, hSF, hUF⟩ := hstep
          exact ⟨pcF, hiF, hpcF, hsF, hszF, hPF, hAF, hSF, (fun h => by cases h), hUF⟩
  obtain ⟨pcLoop, hiLoop, hpcLoop, hsLoop, hszLoop, hPL, hAL, hSL, hBL, hUL⟩ := hloop
  have htailOk : (desc.signExt = false ∧ desc.doneOff = loopDoneOff) ∨
      (desc.signExt = true ∧
        LebSlebTailSpec fn.entry.toNat slice loopDoneOff desc.doneOff desc.sAcc desc.sSh
          desc.sByte desc.sLo desc.sTmp) := by
    rcases hcases with ⟨_, hus⟩ | ⟨_, hrs⟩; exact hus.tailOk; exact hrs.tailOk
  rcases htailOk with ⟨hseF, hdEq⟩ | ⟨hseT, htail⟩
  · have hrEq' : r = r0 := by simp [r, hseF]
    rw [hrEq']
    refine ⟨pcLoop, hiLoop, ?_, hsLoop, hszLoop, hPL, hAL, hSL, hUL⟩
    cases hre : r0.exit
    · rw [hre] at hpcLoop; dsimp only [Leb128KernelDesc.exitOff]; rw [hdEq]; exact hpcLoop
    · rw [hre] at hpcLoop; exact hpcLoop
  · have hrEq' : r = applySleb128SignExt r0 := by simp [r, hseT]
    rw [hrEq']
    cases hre : r0.exit with
    | fail =>
      have happF : applySleb128SignExt r0 = r0 := by
        unfold applySleb128SignExt withSlebExt; cases r0; simp only at hre; subst hre; rfl
      rw [happF]; try rw [hre] at hpcLoop ⊢
      dsimp only [Leb128KernelDesc.exitOff] at hpcLoop ⊢
      exact ⟨pcLoop, hiLoop, hpcLoop, hsLoop, hszLoop, hPL, hAL, hSL, hUL⟩
    | done =>
      simp only [hre] at hpcLoop
      have hhiL : hiLoop.size < USize.size := hszLoop ▸ hhi
      have hnsL : fn.numSlots.toNat * 8 ≤ hiLoop.size := hszLoop.symm ▸ hns
      obtain ⟨pcEnd, hiEnd, hpcE, hsTail, hszE, hPE, hAE, hSE, hUE⟩ :=
        exec_sleb128Tail hwf hcode hnsL hhiL hmem hvp htail hpcLoop (hBL hre)
      have happlyEq :
          applySleb128SignExt (Leb128Result.mk .done (getSlotD hiLoop desc.sPtr)
            (getSlotD hiLoop desc.sAcc) (getSlotD hiLoop desc.sSh) r0.lastByte) =
          applySleb128SignExt r0 := by
        rw [hPL, hAL, hSL]; cases r0; simp only at hre; subst hre; rfl
      have hexDone : (applySleb128SignExt r0).exit = .done := by
        unfold applySleb128SignExt withSlebExt; rw [hre]; dsimp only
        split; · rfl
        split <;> rfl
      rw [happlyEq] at hPE hAE hSE
      exact ⟨pcEnd, hiEnd, by rw [hexDone]; exact hpcE, .trans hsLoop hsTail,
        hszE.trans hszLoop, hPE, hAE, hSE, fun s hu => (hUE s hu).trans (hUL s hu)⟩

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
  have mkAgree : ∀ (hvp : LebValProps fn.numSlots.toNat liveIn desc)
      {r : Leb128Result} (hhi'Sz : hi'.size = hi.size)
      (hP' : getSlotD hi' desc.sPtr = r.ptr) (hA' : getSlotD hi' desc.sAcc = r.acc)
      (hS' : getSlotD hi' desc.sSh = r.sh)
      (hO' : ∀ s, s ≠ desc.sPtr → s ≠ desc.sAcc → s ≠ desc.sSh →
        getSlotD hi' s = getSlotD hi s)
      (hiEnd : ByteArray) (ex : Leb128Exit),
      hiEnd.size = hi.size →
      getSlotD hiEnd desc.sPtr = r.ptr → getSlotD hiEnd desc.sAcc = r.acc →
      getSlotD hiEnd desc.sSh = r.sh →
      (∀ s, LebUntouched desc s → getSlotD hiEnd s = getSlotD hi s) →
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.exitOff ex) #[]) hiEnd hi' := by
    intro hvp r hhi'Sz hP' hA' hS' hO' hiEnd ex hESz hPE hAE hSE hUE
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
      · have := hus.hdrEndLt; omega
      · have := hrs.loopDoneLt; have := hrs.loopDoneEq; omega
    obtain ⟨pc0, hi0, hpc0, hsPro, hsz0, hA0, hS0, hO0⟩ :=
      exec_leb128ZeroPrologue hwf hcode hns hhi hmem hvp0 h0 h1 hslots hhdr2Lt hpc
    have hhi0 : hi0.size < USize.size := hsz0 ▸ hhi
    have hns0 : fn.numSlots.toNat * 8 ≤ hi0.size := hsz0.symm ▸ hns
    have hscan0' : scanLeb128U64 mem (getSlotD hi0 d0.sPtr) (getSlotD hi0 d0.sEnd)
        (getSlotD hi0 d0.sAcc) (getSlotD hi0 d0.sSh) d0.maxShift d0.ptrCmpGe d0.isRotated =
        some r0 := by
      rw [hO0 d0.sPtr hvp0.ptrAcc hvp0.ptrSh, hO0 d0.sEnd hvp0.endAcc hvp0.endSh, hA0, hS0]
      exact hscan0
    obtain ⟨pcEnd, hiEnd, hpcEnd, hsBody, hszE, hPE, hAE, hSE, hUE⟩ :=
      matchLeb128LoopAt_exec hwf hcode hvp0 hcases0 (hd0Hdr ▸ hpc0) hns0 hhi0 hmem hscan0'
    rw [← hrEq] at hpcEnd hPE hAE hSE
    subst exit
    refine ⟨pcEnd, hiEnd, hpcEnd, .trans hsPro hsBody,
      mkAgree hvpZ hhi'Sz hP' hA' hS' hO' hiEnd r.exit (hszE.trans hsz0) hPE hAE hSE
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
      mkAgree hvp hhi'Sz hP' hA' hS' hO' hiEnd r.exit hszE hPE hAE hSE hUE, hszE, hhi'Sz⟩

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
  obtain ⟨hPtr, hEnd, hAcc, hSh, hPA, hPS, hAS⟩ := hok
  simp only [leb128DescSlotsLive, Bool.and_eq_true, Bool.or_eq_true] at hlive
  obtain ⟨⟨hlP, hlE⟩, hlAZ⟩ := hlive
  have hslotEq : ∀ (s : Slot), s.toNat < ns.toNat → hdrRow.getD s.toNat false = true →
      getSlotD hi s = AVM.frameGet af s := fun s hs hlv =>
    frameLiveRel_getSlotD_eq hrel hs hlv
  rw [execLeb128KernelHi_eq_spec] at hrun
  split at hrun; rotate_left; cases hrun; rename_i hmem
  split at hrun; rotate_left; cases hrun; rename_i hOkP
  split at hrun; rotate_left; cases hrun; rename_i hOkE
  split at hrun; rotate_left; cases hrun; rename_i hOkA
  split at hrun; rotate_left; cases hrun; rename_i hOkS
  dsimp only at hrun
  have hEqP : Frame.get hi desc.sPtr hOkP hhi = AVM.frameGet af desc.sPtr :=
    (getSlotD_eq hOkP hhi).symm.trans (hslotEq desc.sPtr hPtr hlP)
  have hEqE : Frame.get hi desc.sEnd hOkE hhi = AVM.frameGet af desc.sEnd :=
    (getSlotD_eq hOkE hhi).symm.trans (hslotEq desc.sEnd hEnd hlE)
  have hEqA : (if desc.zeroInit then 0 else Frame.get hi desc.sAcc hOkA hhi) =
      (if desc.zeroInit then 0 else AVM.frameGet af desc.sAcc) := by
    cases hzi : desc.zeroInit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hlAZ with h | ⟨hlA, _⟩
      · cases hzi.symm.trans h
      · exact (getSlotD_eq hOkA hhi).symm.trans (hslotEq desc.sAcc hAcc hlA)
    · rfl
  have hEqS : (if desc.zeroInit then 0 else Frame.get hi desc.sSh hOkS hhi) =
      (if desc.zeroInit then 0 else AVM.frameGet af desc.sSh) := by
    cases hzi : desc.zeroInit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hlAZ with h | ⟨_, hlS⟩
      · cases hzi.symm.trans h
      · exact (getSlotD_eq hOkS hhi).symm.trans (hslotEq desc.sSh hSh hlS)
    · rfl
  cases hres : (if desc.signExt then
      scanLeb128I64 mem (Frame.get hi desc.sPtr hOkP hhi) (Frame.get hi desc.sEnd hOkE hhi)
        (if desc.zeroInit then 0 else Frame.get hi desc.sAcc hOkA hhi)
        (if desc.zeroInit then 0 else Frame.get hi desc.sSh hOkS hhi)
        desc.maxShift desc.ptrCmpGe desc.isRotated
    else
      scanLeb128U64 mem (Frame.get hi desc.sPtr hOkP hhi) (Frame.get hi desc.sEnd hOkE hhi)
        (if desc.zeroInit then 0 else Frame.get hi desc.sAcc hOkA hhi)
        (if desc.zeroInit then 0 else Frame.get hi desc.sSh hOkS hhi)
        desc.maxShift desc.ptrCmpGe desc.isRotated) with
  | none => rw [hres] at hrun; cases hrun
  | some r =>
    rw [hres] at hrun; injection hrun with hp; injection hp with hex hhi'Eq
    have hsz3 : hi'.size = hi.size := by
      rw [← hhi'Eq]
      exact (Frame.set_size _ _ _ _ _).trans
        ((Frame.set_size _ _ _ _ _).trans (Frame.set_size _ _ _ _ _))
    subst hex; subst hhi'Eq
    let f1 := AVM.frameSet af desc.sPtr r.ptr
    let f2 := AVM.frameSet f1 desc.sAcc r.acc
    let f3 := AVM.frameSet f2 desc.sSh r.sh
    have hlen1 : f1.length = ns.toNat := by simp [f1, AVM.frameSet, hrel.1]
    have hlen2 : f2.length = ns.toNat := by simp [f2, AVM.frameSet, hlen1]
    have hlen3 : f3.length = ns.toNat := by simp [f3, AVM.frameSet, hlen2]
    refine ⟨f3, ?_, hsz3, hlen3, hexitSz, hsz3.symm ▸ hrel.2.2.1, hsz3.symm ▸ hhi,
      fun s hs hlv hokS hszS => ?_⟩
    · unfold execLeb128KernelFrame; simp only [hmem, ↓reduceIte]
      rw [← hEqP, ← hEqE, ← hEqA, ← hEqS, hres]
    · rw [← getSlotD_eq hokS hszS,
        frameGet_frameSet hlen2 hSh, frameGet_frameSet hlen1 hAcc,
        frameGet_frameSet hrel.1 hPtr]
      by_cases h3 : s = desc.sSh
      · subst h3; simp only [↓reduceIte]; exact getSlotD_set_same _ _
      by_cases h2 : s = desc.sAcc
      · subst h2; simp only [h3, ↓reduceIte]
        exact (getSlotD_set_ne _ _ h3).trans (getSlotD_set_same _ _)
      by_cases h1 : s = desc.sPtr
      · subst h1; simp only [h3, h2, ↓reduceIte]
        exact (getSlotD_set_ne _ _ h3).trans
          ((getSlotD_set_ne _ _ h2).trans (getSlotD_set_same _ _))
      simp only [h3, h2, h1, ↓reduceIte]
      exact ((getSlotD_set_ne _ _ h3).trans
        ((getSlotD_set_ne _ _ h2).trans (getSlotD_set_ne _ _ h1))).trans
        (hslotEq s hs (hprop s.toNat hs hlv
          (fun h => h1 (UInt16.toNat.inj h))
          (fun h => h2 (UInt16.toNat.inj h))
          (fun h => h3 (UInt16.toNat.inj h))))

end LeanQbe.T.FastInterp
