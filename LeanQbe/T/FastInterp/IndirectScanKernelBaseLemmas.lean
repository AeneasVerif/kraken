/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.IndirectScanKernel
public import LeanQbe.T.FastInterp.KernelProofBase
public import LeanQbe.T.FastInterp.ScanKernelDecLemmas

import LeanQbe.T.OpsLemmas

/-!
# Soundness & Concrete Equivalence for `IndirectScanKernel` (`subop = 6`)

Proves `checkIndirectScanAt_sound` (`PackedStepRel` + `FrameLiveAgree`) and
`indirectScan_concrete_equiv` (`VMSafeSteps` + `FrameLiveAgree`) for all 5 modes of
`IndirectScanKernel` (`u32U8`, `i32AbsScan`, `i32AbsClear`, `u32U32Count`, `link32U8`),
`<= std3`, `0` sorry, `0` warnings.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T
set_option autoImplicit false

/-! ## 1. Shared `LocalSteps` Micro-Step Lemmas -/

public theorem indCommArg?_spec {a b key res : Slot} (h : indCommArg? a b key = some res) :
    (a = key ∧ b = res ∧ b ≠ key) ∨ (b = key ∧ a = res ∧ a ≠ key) := by
  unfold indCommArg? at h
  by_cases h1 : (a == key && b != key) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
    exact Or.inl ⟨h1.1, h, h1.2⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (b == key && a != key) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2
      exact Or.inr ⟨h2.1, h, h2.2⟩
    · simp [h2] at h

public theorem ind_u64_and_allOnes (x : UInt64) : x &&& 0xffffffffffffffff = x :=
  UInt64.toNat.inj (by
    rw [UInt64.toNat_and]; change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt])

public theorem indOk {hi : ByteArray} {ns : UInt16} {s : Slot}
    (hns : ns.toNat * 8 ≤ hi.size) (h : s.toNat < ns.toNat) : s.toNat * 8 + 7 < hi.size :=
  slotOk_of_lt hns h

public theorem indMeta {hi0 hi : ByteArray} {ns : UInt16}
    (hsz : hi.size = hi0.size) (hhi0 : hi0.size < USize.size) (hns0 : ns.toNat * 8 ≤ hi0.size) :
    hi.size < USize.size ∧ ns.toNat * 8 ≤ hi.size :=
  ⟨by rw [hsz]; exact hhi0, by rw [hsz]; exact hns0⟩

private theorem ind_step_add1_mask32 {i : UInt64} (hlt : i < 0xffffffff) :
    (i + 1) &&& 0xffffffff = i + 1 := by
  have hi : i.toNat < 0xffffffff := hlt
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  apply UInt64.toNat.inj; rw [UInt64.toNat_and]
  change ((i + 1).toNat &&& (2 ^ 32 - 1)) = (i + 1).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

private theorem ind_vmEvalCmp_slt0 (x : UInt64) :
    (VM.vmEvalCmp 6 0 x 0 != 0) = indIsNeg64 x := by
  rw [VM.vmEvalCmp_eq]; unfold evalCmp evalCmpBool indIsNeg64 sext64
  have hl0 : x <<< (0 : UInt64) = x := by
    apply UInt64.toNat.inj; rw [UInt64.toNat_shiftLeft]
    simp [Nat.shiftLeft_zero, Nat.mod_eq_of_lt x.toNat_lt]
  have hr0 : x.toInt64 >>> (0 : Int64) = x.toInt64 := by apply Int64.toBitVec_inj.mp; simp
  have hsh0 : (0 : UInt8).toUInt64 = 0 := rfl
  have h0l : (0 : UInt64) <<< (0 : UInt64) = 0 := by decide
  have h0i : (0 : UInt64).toInt64 = 0 := rfl
  have h0r : (0 : Int64) >>> (0 : Int64) = 0 := by decide
  simp only [hsh0, hl0, h0l]; rw [h0i, hr0, h0r]; by_cases h : x.toInt64 < 0 <;> simp [h]

private theorem ind_sext32_eq (x : UInt64) : VM.vmEvalSext 32 0xffffffffffffffff x =
  indSext32 x := by
  unfold VM.vmEvalSext VM.vmSext64 indSext32; rw [ind_u64_and_allOnes]; rfl

private theorem ind_sext8_eq (x : UInt64) : VM.vmEvalSext 56 0xffffffffffffffff x = indSext8 x := by
  unfold VM.vmEvalSext VM.vmSext64 indSext8; rw [ind_u64_and_allOnes]; rfl

public abbrev ind_frameLiveAgree_of_getSlotD := @sc_frameLiveAgree_of_getSlotD
public abbrev ind_vmEvalCmp_eq0 := @sc_vmEvalCmp_eq0
public abbrev ind_step_ld1 := @sc_step_ld1
public abbrev ind_step_shlI := @sc_step_shlI
public abbrev ind_step_cmpI := @sc_step_cmpI
private abbrev ind_step_jnz := @sc_step_jnz
public abbrev ind_step_jeq := @sc_step_jeq
public abbrev ind_step_jult := @sc_step_jult
public abbrev ind_step_incjlt := @sc_step_incjlt
public abbrev ind_step_jmp := @sc_step_jmp

public abbrev IndCode (P : Prog) (fn : FnInfo) (slice : Array Instr) : Prop :=
  ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧ P.code[fn.entry.toNat + k]? = slice[k]?

section IndSteps
variable {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat} {pc : USize} {hi mem :
  ByteArray}

public theorem ind_step_ld1x {d b i : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.ld1x d b i 0 255)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hfit : (getSlotD hi b + getSlotD hi i).toUSize.toNat < mem.size) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (ld1 mem (getSlotD hi b + getSlotD hi i).toUSize hfit) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  have haddr : Frame.get hi b hb hhi + Frame.get hi i hiOk hhi + 0 =
      getSlotD hi b + getSlotD hi i := by
    rw [← getSlotD_eq hb hhi, ← getSlotD_eq hiOk hhi, UInt64.add_zero]
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, hb, hiOk, fun _ _ _ => by rw [haddr]; exact hfit⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [ld1_off_congr (congrArg UInt64.toUSize haddr) (by rw [haddr]; exact hfit) hfit, sc_and255_ld1]

public theorem ind_step_ld4 {d a : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.ld4 d a 0xffffffff)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a)
    (hfit : (getSlotD hi a).toUSize.toNat + 3 < mem.size) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (ld4 mem (getSlotD hi a).toUSize hfit hsz) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha, fun _ _ => by rwa [← getSlotD_eq ha hhi]⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [ld4_off_congr (congrArg UInt64.toUSize (getSlotD_eq ha hhi).symm)
    (by rwa [← getSlotD_eq ha hhi]) hfit (hsz := hsz), sc_and32_ld4]

public theorem ind_step_ld4x {d b i : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.ld4x d b i 0 0xffffffff)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hfit : (indU32Addr (getSlotD hi b) (getSlotD hi i)).toUSize.toNat + 3 < mem.size) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (ld4 mem (indU32Addr (getSlotD hi b) (getSlotD hi i)).toUSize hfit hsz)
        hd hhi) mem ∧ (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  sc_step_ld4x hwf hcode hins hpc hnext hsz hhi hd hb hiOk hfit

private theorem ind_step_st1 {v a : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.st1 v a)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hv : Frame.SlotOk hi v) (ha : Frame.SlotOk hi a)
    (hfit : (getSlotD hi a).toUSize.toNat < mem.size) :
    LocalSteps P pc hi mem (pc + 1) hi (st1 mem (getSlotD hi a).toUSize (getSlotD hi v) hfit) ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hv, ha, fun _ _ => by rwa [← getSlotD_eq ha hhi]⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [← getSlotD_eq hv hhi, st1_off_congr (congrArg UInt64.toUSize (getSlotD_eq ha hhi).symm)
    (by rwa [← getSlotD_eq ha hhi]) hfit]

public theorem ind_step_addM {d a b : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.addM d a b 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a + getSlotD hi b) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha, hb⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi, ind_u64_and_allOnes]

private theorem ind_step_subM {d a b : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.subM d a b 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a - getSlotD hi b) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha, hb⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi, ind_u64_and_allOnes]

private theorem ind_step_xor {d a b : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.xor d a b)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a ^^^ getSlotD hi b) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha, hb⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi]

public theorem ind_step_addI {d a : Slot} {imm mask : UInt64}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.addI d a imm mask)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d ((getSlotD hi a + imm) &&& mask) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha⟩ ?_, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]

public theorem ind_step_andI {d a : Slot} {imm : UInt64}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.andI d a imm)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a &&& imm) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha⟩ ?_, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]

private theorem ind_step_sext {d a : Slot} {sh : UInt8}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.sext d a sh 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (VM.vmEvalSext sh 0xffffffffffffffff (getSlotD hi a)) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha⟩ ?_, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]

private theorem ind_step_ashrI63 {d a : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.ashrI d a 63 0 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (indAshr63 (getSlotD hi a)) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha⟩ ?_, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux, VM.vmEvalAshrI, indAshr63]
  rw [← getSlotD_eq ha hhi, ind_u64_and_allOnes]; rfl

private theorem ind_step_negM {d a : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.negM d a 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (0 - getSlotD hi a) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha⟩ ?_, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, ind_u64_and_allOnes]

public theorem ind_step_mov {d a : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.mov d a)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha⟩ ?_, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]

private theorem ind_step_movI {d : Slot} {imm : UInt64}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.movI d imm)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d imm hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  exact ⟨.one hlt hsz hhi hcd rfl hd rfl, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩

public theorem ind_step_select {d c a b : Slot}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.select d c a b)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hc : Frame.SlotOk hi c)
    (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (if getSlotD hi c != 0 then getSlotD hi a else getSlotD hi b) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, hc, ha, hb⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [← getSlotD_eq hc hhi, ← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi]

public theorem ind_step_jeqI {a : Slot} {imm : UInt64} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.jeqI a imm tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (if getSlotD hi a == imm then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ha ?_, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]

public theorem ind_step_jneI {a : Slot} {imm : UInt64} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.jneI a imm tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (if getSlotD hi a != imm then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ha ?_, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]

private theorem ind_step_jne {a b : Slot} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.jne a b tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (if getSlotD hi a != getSlotD hi b then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨ha, hb⟩ ?_, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi]

private theorem ind_step_jvge {b i : Slot} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.jvge b i tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hfit : (getSlotD hi b + getSlotD hi i).toUSize.toNat < mem.size) :
    let v := ld1 mem (getSlotD hi b + getSlotD hi i).toUSize hfit
    LocalSteps P pc hi mem (if (v &&& 0x80) == 0 then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  have haddr : Frame.get hi b hb hhi + Frame.get hi i hiOk hhi = getSlotD hi b + getSlotD hi i := by
    rw [← getSlotD_eq hb hhi, ← getSlotD_eq hiOk hhi]
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hb, hiOk, fun _ _ _ => by rw [haddr]; exact hfit⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [ld1_off_congr (congrArg UInt64.toUSize haddr) (by rw [haddr]; exact hfit) hfit]

public theorem ind_step_jvgt {b i : Slot} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.jvgt b i tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hfit : (getSlotD hi b + getSlotD hi i).toUSize.toNat < mem.size) :
    let v := ld1 mem (getSlotD hi b + getSlotD hi i).toUSize hfit
    LocalSteps P pc hi mem (if v - 1 < 0x7f then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  have haddr : Frame.get hi b hb hhi + Frame.get hi i hiOk hhi = getSlotD hi b + getSlotD hi i := by
    rw [← getSlotD_eq hb hhi, ← getSlotD_eq hiOk hhi]
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hb, hiOk, fun _ _ _ => by rw [haddr]; exact hfit⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [ld1_off_congr (congrArg UInt64.toUSize haddr) (by rw [haddr]; exact hfit) hfit]

public theorem ind_step_cmpI_ne0 {d a : Slot} {sh : UInt8} (hwf : Prog.wf P = true)
    (hcode : IndCode P fn slice) (hins : slice[off]? = some (.cmpI 1 d a 0 sh))
    (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (if getSlotD hi a != 0 then 1 else 0) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha⟩ ?_, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux, VM.vmEvalCmp]; rw [← getSlotD_eq ha hhi]
  by_cases h : getSlotD hi a = 0 <;> simp [h] <;> rfl

public theorem ind_step_ld4x_disp4 {d b i : Slot} (hwf : Prog.wf P = true)
    (hcode : IndCode P fn slice) (hins : slice[off]? = some (.ld4x d b i 4 0xffffffff))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hfit : (indU32Addr (getSlotD hi b) (getSlotD hi i + 1)).toUSize.toNat + 3 < mem.size) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d
        (ld4 mem (indU32Addr (getSlotD hi b) (getSlotD hi i + 1)).toUSize hfit hsz) hd hhi)
      mem ∧ (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  have haddr : getSlotD hi b + (getSlotD hi i <<< 2) + 4 =
      indU32Addr (getSlotD hi b) (getSlotD hi i + 1) := by
    unfold indU32Addr
    have hsh : (getSlotD hi i + 1) <<< 2 = (getSlotD hi i <<< 2) + 4 := UInt64.toNat.inj (by
      simp only [UInt64.toNat_shiftLeft, UInt64.toNat_add,
        show (2 : UInt64).toNat % 64 = 2 from rfl,
        show (1 : UInt64).toNat = 1 from rfl, show (4 : UInt64).toNat = 4 from rfl,
        Nat.shiftLeft_eq]; omega)
    rw [hsh, UInt64.add_assoc]
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  have hfit' : (Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< 2) + 4).toUSize.toNat + 3 <
      mem.size := by rw [← getSlotD_eq hb hhi, ← getSlotD_eq hiOk hhi, haddr]; exact hfit
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, hb, hiOk, fun _ _ _ => hfit'⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  have hld := ld4_off_congr (mem := mem) (hsz := hsz)
    (show (Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< 2) + 4).toUSize =
      (indU32Addr (getSlotD hi b) (getSlotD hi i + 1)).toUSize by
      rw [← getSlotD_eq hb hhi, ← getSlotD_eq hiOk hhi, haddr]) hfit' hfit
  have hmask : ld4 mem (indU32Addr (getSlotD hi b) (getSlotD hi i + 1)).toUSize hfit hsz &&&
      0xffffffff = ld4 mem (indU32Addr (getSlotD hi b) (getSlotD hi i + 1)).toUSize hfit hsz := by
    unfold ld4
    have hlt32 : (mem.ugetUInt32LE (indU32Addr (getSlotD hi b) (getSlotD hi i + 1)).toUSize
        (by omega)).toNat < 2 ^ 32 := UInt32.toNat_lt _
    apply UInt64.toNat.inj; rw [UInt64.toNat_and, UInt32.toNat_toUInt64]
    change _ &&& (2 ^ 32 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt32]
  rw [hld, hmask]

public theorem ind_step_jtst {a : Slot} {imm : UInt64} {tgt : UInt32} (hwf : Prog.wf P = true)
    (hcode : IndCode P fn slice) (hins : slice[off]? = some (.jtst a imm tgt))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (if (getSlotD hi a &&& imm) != 0 then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ha ?_, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]

public theorem ind_step_jsgt8 {a : Slot} {tgt : UInt32} (hwf : Prog.wf P = true)
    (hcode : IndCode P fn slice) (hins : slice[off]? = some (.jsgt8 a tgt))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (if (getSlotD hi a &&& 0xff) - 1 < 0x7f then tgt.toUSize else pc + 1)
      hi mem ∧ (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ha ?_, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]

public theorem ind_step_st4x {v b i : Slot} {disp : UInt64} (hwf : Prog.wf P = true)
    (hcode : IndCode P fn slice) (hins : slice[off]? = some (.st4x v b i disp))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hv : Frame.SlotOk hi v) (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hfit : (getSlotD hi b + (getSlotD hi i <<< 2) + disp).toUSize.toNat + 3 < mem.size) :
    LocalSteps P pc hi mem (pc + 1) hi
      (st4 mem (getSlotD hi b + (getSlotD hi i <<< 2) + disp).toUSize (getSlotD hi v) hfit hsz) ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  have haddr : Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< 2) + disp =
      getSlotD hi b + (getSlotD hi i <<< 2) + disp := by
    rw [← getSlotD_eq hb hhi, ← getSlotD_eq hiOk hhi]
  have hfit' : (Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< 2) + disp).toUSize.toNat + 3 <
      mem.size := by rw [haddr]; exact hfit
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hv, hb, hiOk, fun _ _ _ => hfit'⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; simp only [dite_eq_ite, ite_self, ← getSlotD_eq hv hhi]
  have heq : (Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< 2) + disp).toUSize =
      (getSlotD hi b + (getSlotD hi i <<< 2) + disp).toUSize := congrArg UInt64.toUSize haddr
  have hst : st4 mem (Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< 2) + disp).toUSize
      (getSlotD hi v) hfit' hsz =
      st4 mem (getSlotD hi b + (getSlotD hi i <<< 2) + disp).toUSize (getSlotD hi v) hfit hsz := by
    generalize hfit' = hf1; revert hf1; rw [heq]; intro _; rfl
  rw [hst]

end IndSteps

/-! ## 2. Mode A (`u32_u8_scan`) Soundness -/

private structure IndU32U8IterContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (d : IndU32U8Desc) : Prop where
  fLiveSz : (liveIn.getD d.foundOff #[]).size = fn.numSlots.toNat
  eLiveSz : (liveIn.getD d.exitOff #[]).size = fn.numSlots.toNat
  sIdxLt : d.sIdx.toNat < fn.numSlots.toNat
  sLimLt : d.sLim.toNat < fn.numSlots.toNat
  sArrLt : d.sArr.toNat < fn.numSlots.toNat
  sTblLt : d.sTbl.toNat < fn.numSlots.toNat
  sCandLt : d.sCand.toNat < fn.numSlots.toNat
  sOffLt : ∀ sO, d.sOff? = some sO → sO.toNat < fn.numSlots.toNat
  sValLt : ∀ sV, d.sVal? = some sV → sV.toNat < fn.numSlots.toNat
  step1 : ∀ (pc : USize) (hi mem : ByteArray) (hsz : mem.size < USize.size),
      hi.size < USize.size → fn.numSlots.toNat * 8 ≤ hi.size →
      pc.toNat = fn.entry.toNat + d.headerOff →
      let off := match d.sOff? with | none => 0 | some sO => getSlotD hi sO
      let idxEff := if d.sOff?.isSome then off + getSlotD hi d.sIdx else getSlotD hi d.sIdx
      let a4 := indU32Addr (getSlotD hi d.sArr) idxEff
      ∀ (h4 : indAddr4Ok mem.size.toUInt64 a4 = true),
      let cand := ld4 mem a4.toUSize (indAddr4Ok_lt hsz h4) hsz
      let a1 := getSlotD hi d.sTbl + cand
      ∀ (h1 : indAddr1Ok mem.size.toUInt64 a1 = true),
      let v := ld1 mem a1.toUSize (indAddr1Ok_lt hsz h1)
      if indU8Hit d.cmpKind d.imm v then
        ∃ pcN hiN, pcN.toNat = fn.entry.toNat + d.foundOff ∧
          LocalSteps P pc hi mem pcN hiN mem ∧ hiN.size = hi.size ∧
          getSlotD hiN d.sIdx = getSlotD hi d.sIdx ∧
          getSlotD hiN d.sCand = cand ∧
          (∀ sV, d.sVal? = some sV → getSlotD hiN sV = v) ∧
          (∀ s : Slot, s.toNat < fn.numSlots.toNat → s ≠ d.sIdx → s ≠ d.sCand →
            d.sVal? ≠ some s → (liveIn.getD d.foundOff #[]).getD s.toNat false = true →
            getSlotD hiN s = getSlotD hi s)
      else
        (if d.idx32 then getSlotD hi d.sIdx < 0xffffffff
         else getSlotD hi d.sIdx < 0xffffffffffffffff) →
        let i1 := getSlotD hi d.sIdx + 1
        ∃ pcN hiN,
          pcN.toNat = fn.entry.toNat +
            (if i1 < getSlotD hi d.sLim then d.headerOff else d.exitOff) ∧
          LocalSteps P pc hi mem pcN hiN mem ∧ hiN.size = hi.size ∧
          getSlotD hiN d.sIdx = i1 ∧ getSlotD hiN d.sCand = cand ∧
          getSlotD hiN d.sLim = getSlotD hi d.sLim ∧
          getSlotD hiN d.sArr = getSlotD hi d.sArr ∧
          getSlotD hiN d.sTbl = getSlotD hi d.sTbl ∧
          (∀ sO, d.sOff? = some sO → getSlotD hiN sO = getSlotD hi sO) ∧
          (∀ sV, d.sVal? = some sV → getSlotD hiN sV = v) ∧
          (∀ s : Slot, s.toNat < fn.numSlots.toNat → s ≠ d.sIdx → s ≠ d.sCand →
            d.sVal? ≠ some s →
            ((liveIn.getD d.foundOff #[]).getD s.toNat false = true ∨
             (liveIn.getD d.exitOff #[]).getD s.toNat false = true) →
            getSlotD hiN s = getSlotD hi s)

private theorem checkIndU32U8At_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32U8Desc}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkIndU32U8At fn slice liveIn st = some d) :
    IndU32U8IterContract P fn liveIn d := by
  unfold checkIndU32U8At at hchk; dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size) = false := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    split at hchk
    · -- Form A1
      rename_i d1 hf1; simp only [Option.some.injEq] at hchk; subst hchk
      split at hf1; rotate_left; cases hf1
      rename_i hst5
      split at hf1 <;> try cases hf1
      rename_i sCand sArr sIdx sVal sTbl sCand1 i2 sIdx3d sIdx3s maskIdx sIdx4 sLim backPc
        hs0 hs1 hs2 hs3 hs4
      cases hidx32 : (if maskIdx == 0xffffffff then some true
          else if maskIdx == 0xffffffffffffffff then some false else none) with
      | none => rw [hidx32] at hf1; cases i2 <;> simp at hf1
      | some idx32 =>
      rw [hidx32] at hf1
      have hbrSplit : ∃ (cmpKind : UInt8) (v2 : Slot) (imm : UInt64) (foundPc : UInt32),
          ((cmpKind = 0 ∧ i2 = .jneI v2 imm foundPc) ∨
           (cmpKind = 1 ∧ i2 = .jeqI v2 imm foundPc)) ∧
          (if fn.entry.toNat ≤ foundPc.toNat then
            let foundOff := foundPc.toNat - fn.entry.toNat
            let exitOff := st + 5
            let fLive := liveIn.getD foundOff #[]
            let eLive := liveIn.getD exitOff #[]
            let sVal? : Option Slot :=
              if fLive.getD sVal.toNat false || eLive.getD sVal.toNat false then some sVal
              else none
            let core : List Slot := [sIdx, sLim, sArr, sTbl, sCand, sVal]
            let pcsOk :=
              foundOff < slice.size && backPc.toNat == fn.entry.toNat + st &&
              fLive.size == fn.numSlots.toNat && eLive.size == fn.numSlots.toNat
            let regsOk :=
              sCand1 == sCand && v2 == sVal && sIdx3d == sIdx && sIdx3s == sIdx && sIdx4 == sIdx
            let boundsOk := core.all (·.toNat < fn.numSlots.toNat)
            let disjOk :=
              sIdx != sLim && sIdx != sArr && sIdx != sTbl && sIdx != sCand && sIdx != sVal &&
              sLim != sArr && sLim != sTbl && sLim != sCand && sLim != sVal &&
              sArr != sTbl && sArr != sCand && sArr != sVal &&
              sTbl != sCand && sTbl != sVal && sCand != sVal
            if pcsOk && regsOk && boundsOk && disjOk then
              some {
                sIdx := sIdx, sLim := sLim, sArr := sArr, sTbl := sTbl, sCand := sCand,
                sOff? := none, sVal? := sVal?, cmpKind := cmpKind, imm := imm, idx32 := idx32,
                headerOff := st, foundOff := foundOff, exitOff := exitOff
              }
            else none
          else none) = some d1 := by
        cases i2 <;> simp only at hf1 <;> try cases hf1
        · exact ⟨1, _, _, _, Or.inr ⟨rfl, rfl⟩, hf1⟩
        · exact ⟨0, _, _, _, Or.inl ⟨rfl, rfl⟩, hf1⟩
      obtain ⟨cmpKind, v2, imm, foundPc, hbrCase, hf1⟩ := hbrSplit
      by_cases hFndLe : fn.entry.toNat ≤ foundPc.toNat
      rotate_left
      · simp [hFndLe] at hf1
      simp only [hFndLe, ↓reduceIte] at hf1
      obtain ⟨hcond, hEq⟩ := ite_some_eq_some hf1; subst hEq
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
        List.all_cons, List.all_nil, Bool.and_true] at hcond
      rcases hcond with ⟨⟨⟨hPcs, hRegs⟩, hBds⟩, hDisj⟩
      rcases hPcs with ⟨⟨⟨hFndLt, hBackEq⟩, hFSz⟩, hESz⟩
      rcases hRegs with ⟨⟨⟨⟨heqC1, heqV2⟩, heq3d⟩, heq3s⟩, heq4⟩
      subst sCand1; subst v2; subst sIdx3d; subst sIdx3s; subst sIdx4
      rcases hBds with ⟨hIdxLt, hLimLt, hArrLt, hTblLt, hCandLt, hValLt⟩
      rcases hDisj with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hILim, hIArr⟩, hITbl⟩, hICand⟩, hIVal⟩, hLimArr⟩, hLimTbl⟩,
        hLimCand⟩, hLimVal⟩, hArrTbl⟩, hArrCand⟩, hArrVal⟩, hTblCand⟩, hTblVal⟩, hCandVal⟩
      refine ⟨hFSz, hESz, hIdxLt, hLimLt, hArrLt, hTblLt, hCandLt, (fun _ h => by cases h),
        (fun sV h => by split at h <;> cases h; exact hValLt), ?_⟩
      intro pc hi mem hsz hhi hns hpc; dsimp only; intro h4 h1
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h4 h1 ⊢
      have okC0 := slotOk_of_lt hns hCandLt
      obtain ⟨st0, hpc1⟩ := ind_step_ld4x hwf hcode hs0 hpc (by omega) hsz hhi
        okC0 (slotOk_of_lt hns hArrLt) (slotOk_of_lt hns hIdxLt) (indAddr4Ok_lt hsz h4)
      let cand := ld4 mem (indU32Addr (getSlotD hi sArr) (getSlotD hi sIdx)).toUSize
        (indAddr4Ok_lt hsz h4) hsz
      let hi1 := Frame.set hi sCand cand okC0 hhi
      have hsz1 : hi1.size = hi.size := Frame.set_size ..
      have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
      have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
      have okV1 := slotOk_of_lt hns1 hValLt
      have hTbl1 : getSlotD hi1 sTbl = getSlotD hi sTbl := getSlotD_set_ne okC0 hhi hTblCand
      have hCand1 : getSlotD hi1 sCand = cand := getSlotD_set_same okC0 hhi
      have hfit1 : (getSlotD hi1 sTbl + getSlotD hi1 sCand).toUSize.toNat < mem.size := by
        rw [hTbl1, hCand1]; exact indAddr1Ok_lt hsz h1
      obtain ⟨st1, hpc2⟩ := ind_step_ld1x hwf hcode hs1 hpc1 (by omega) hsz hhi1
        okV1 (slotOk_of_lt hns1 hTblLt) (slotOk_of_lt hns1 hCandLt) hfit1
      let v := ld1 mem (getSlotD hi sTbl + cand).toUSize (indAddr1Ok_lt hsz h1)
      have hld1Eq : ld1 mem (getSlotD hi1 sTbl + getSlotD hi1 sCand).toUSize hfit1 = v :=
        ld1_off_congr (by rw [hTbl1, hCand1]) hfit1 _
      let hi2 := Frame.set hi1 sVal v okV1 hhi1
      have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
      have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
      have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := by rw [hsz2]; exact hns
      have st1' : LocalSteps P (pc + 1) hi1 mem (pc + 1 + 1) hi2 mem := by
        rw [hld1Eq] at st1; exact st1
      have h2Val : getSlotD hi2 sVal = v := getSlotD_set_same okV1 hhi1
      have h2Cand : getSlotD hi2 sCand = cand := by rw [getSlotD_set_ne okV1 hhi1 hCandVal, hCand1]
      have hpres2 : ∀ s : Slot, s ≠ sCand → s ≠ sVal → getSlotD hi2 s = getSlotD hi s :=
        fun s hC hV => by rw [getSlotD_set_ne okV1 hhi1 hV, getSlotD_set_ne okC0 hhi hC]
      -- Step 2: jneI / jeqI
      have hst2 : LocalSteps P (pc + 1 + 1) hi2 mem
            (if indU8Hit cmpKind imm v then foundPc.toUSize else pc + 1 + 1 + 1) hi2 mem ∧
          (pc + 1 + 1 + 1).toNat = fn.entry.toNat + (st + 3) := by
        rcases hbrCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨s2, hp3⟩ := ind_step_jneI hwf hcode hs2 hpc2 (by omega) hsz hhi2
            (slotOk_of_lt hns2 hValLt)
          rw [h2Val] at s2; exact ⟨by simpa [indU8Hit] using s2, hp3⟩
        · obtain ⟨s2, hp3⟩ := ind_step_jeqI hwf hcode hs2 hpc2 (by omega) hsz hhi2
            (slotOk_of_lt hns2 hValLt)
          rw [h2Val] at s2; exact ⟨by simpa [indU8Hit] using s2, hp3⟩
      obtain ⟨st2, hpc3⟩ := hst2
      by_cases hhit : indU8Hit cmpKind imm v = true
      · simp only [hhit, ↓reduceIte] at st2
        have hhitG : indU8Hit cmpKind imm (ld1 mem (getSlotD hi sTbl +
            ld4 mem (indU32Addr (getSlotD hi sArr) (getSlotD hi sIdx)).toUSize
              (indAddr4Ok_lt hsz h4) hsz).toUSize (indAddr1Ok_lt hsz h1)) = true := hhit
        simp only [hhitG, ↓reduceIte]
        refine ⟨foundPc.toUSize, hi2, by rw [UInt32.toNat_toUSize]; omega,
          (st0.trans st1').trans st2, hsz2, hpres2 sIdx hICand hIVal, h2Cand,
          (fun sV hsV => by split at hsV <;> cases hsV; exact h2Val),
          fun s _ _ hC hV hlv => hpres2 s hC (by
            intro heq; subst heq; apply hV
            have hOr : ((liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]).getD s.toNat false ||
              (liveIn.getD (st + 5) #[]).getD s.toNat false) = true := by rw [hlv]; rfl
            simp only [hOr, ↓reduceIte])⟩
      · have hhitF : indU8Hit cmpKind imm v = false := Bool.eq_false_iff.mpr hhit
        simp only [hhitF, Bool.false_eq_true, ↓reduceIte] at st2
        have hhitGF : indU8Hit cmpKind imm (ld1 mem (getSlotD hi sTbl +
            ld4 mem (indU32Addr (getSlotD hi sArr) (getSlotD hi sIdx)).toUSize
              (indAddr4Ok_lt hsz h4) hsz).toUSize (indAddr1Ok_lt hsz h1)) = false := hhitF
        simp only [hhitGF, Bool.false_eq_true, ↓reduceIte]
        intro hnw
        have okI2 := slotOk_of_lt hns2 hIdxLt
        obtain ⟨st3, hpc4⟩ := ind_step_addI hwf hcode hs3 hpc3 (by omega) hsz hhi2 okI2 okI2
        have hstepMask : (getSlotD hi sIdx + 1) &&& maskIdx = getSlotD hi sIdx + 1 := by
          by_cases hm32 : maskIdx == 0xffffffff
          · simp only [hm32, ↓reduceIte, Option.some.injEq] at hidx32; subst hidx32
            simp only [beq_iff_eq] at hm32; subst hm32
            simp only [↓reduceIte] at hnw; exact ind_step_add1_mask32 hnw
          · simp only [hm32, Bool.false_eq_true, ↓reduceIte] at hidx32
            by_cases hm64 : maskIdx == 0xffffffffffffffff
            · simp only [hm64, ↓reduceIte, Option.some.injEq] at hidx32; subst hidx32
              simp only [beq_iff_eq] at hm64; subst hm64; exact ind_u64_and_allOnes _
            · simp [hm64] at hidx32
        let hi3 := Frame.set hi2 sIdx (getSlotD hi sIdx + 1) okI2 hhi2
        have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
        have hhi3 : hi3.size < USize.size := by rw [hsz3]; exact hhi
        have hns3 : fn.numSlots.toNat * 8 ≤ hi3.size := by rw [hsz3]; exact hns
        have st3' : LocalSteps P (pc + 1 + 1 + 1) hi2 mem (pc + 1 + 1 + 1 + 1) hi3 mem := by
          simpa [hi3, hpres2 sIdx hICand hIVal, hstepMask] using st3
        obtain ⟨st4, hpc5⟩ := ind_step_jult hwf hcode hs4 hpc4 (by omega) hsz hhi3
          (slotOk_of_lt hns3 hIdxLt) (slotOk_of_lt hns3 hLimLt)
        have h3Idx : getSlotD hi3 sIdx = getSlotD hi sIdx + 1 := getSlotD_set_same okI2 hhi2
        have hpres3 : ∀ s : Slot, s ≠ sIdx → s ≠ sCand → s ≠ sVal →
            getSlotD hi3 s = getSlotD hi s := fun s hI hC hV => by
          rw [getSlotD_set_ne okI2 hhi2 hI, hpres2 s hC hV]
        have h3Lim : getSlotD hi3 sLim = getSlotD hi sLim := hpres3 sLim hILim.symm hLimCand hLimVal
        rw [h3Idx, h3Lim] at st4
        refine ⟨if getSlotD hi sIdx + 1 < getSlotD hi sLim then backPc.toUSize
            else pc + 1 + 1 + 1 + 1 + 1, hi3, ?_,
          (((st0.trans st1').trans st2).trans st3').trans st4, hsz3, h3Idx,
          by rw [getSlotD_set_ne okI2 hhi2 hICand.symm, h2Cand],
          h3Lim, hpres3 sArr hIArr.symm hArrCand hArrVal,
          hpres3 sTbl hITbl.symm hTblCand hTblVal, (fun _ h => by cases h),
          (fun sV hsV => by
            split at hsV <;> cases hsV
            rw [getSlotD_set_ne okI2 hhi2 hIVal.symm, h2Val]),
          fun s _ hI hC hV hlv => hpres3 s hI hC (by
            intro heq; subst heq; apply hV
            have hOr : ((liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]).getD s.toNat false ||
              (liveIn.getD (st + 5) #[]).getD s.toNat false) = true := by
              rcases hlv with h | h
              · rw [h]; rfl
              · rw [h]; simp
            simp only [hOr, ↓reduceIte])⟩
        by_cases hlt : getSlotD hi sIdx + 1 < getSlotD hi sLim
        · simp [hlt, UInt32.toNat_toUSize, hBackEq]
        · simp [hlt, hpc5]
    · -- Form A2
      rename_i _
      split at hchk; rotate_left; cases hchk
      rename_i hst4
      split at hchk <;> try cases hchk
      rename_i tTmp a0 b0 sCand sArr tTmp1 i2 sIdx sLim backPc hs0 hs1 hs2 hs3
      cases hmOff : indCommArg? a0 b0 sIdx with
      | none => rw [hmOff] at hchk; cases i2 <;> simp at hchk
      | some sOff =>
      rw [hmOff] at hchk
      have hbrSplit : ∃ (cmpKind : UInt8) (sTbl c2 : Slot) (foundPc : UInt32),
          ((cmpKind = 2 ∧ i2 = .jvge sTbl c2 foundPc) ∨
           (cmpKind = 3 ∧ i2 = .jvgt sTbl c2 foundPc)) ∧
          (if fn.entry.toNat ≤ foundPc.toNat then
            let foundOff := foundPc.toNat - fn.entry.toNat
            let exitOff := st + 4
            let fLive := liveIn.getD foundOff #[]
            let eLive := liveIn.getD exitOff #[]
            let core : List Slot := [sIdx, sLim, sArr, sTbl, sCand, sOff]
            let pcsOk :=
              foundOff < slice.size && backPc.toNat == fn.entry.toNat + st &&
              fLive.size == fn.numSlots.toNat && eLive.size == fn.numSlots.toNat
            let regsOk := tTmp1 == tTmp && c2 == sCand
            let boundsOk := core.all (·.toNat < fn.numSlots.toNat) && tTmp.toNat < fn.numSlots.toNat
            let disjOk :=
              sIdx != sLim && sIdx != sArr && sIdx != sTbl && sIdx != sCand && sIdx != sOff &&
              sLim != sArr && sLim != sTbl && sLim != sCand && sLim != sOff &&
              sArr != sTbl && sArr != sCand && sArr != sOff &&
              sTbl != sCand && sTbl != sOff && sCand != sOff &&
              tTmp != sIdx && tTmp != sLim && tTmp != sArr && tTmp != sTbl && tTmp != sOff
            let deadOk :=
              tTmp == sCand || (!(fLive.getD tTmp.toNat false) && !(eLive.getD tTmp.toNat false))
            if pcsOk && regsOk && boundsOk && disjOk && deadOk then
              some {
                sIdx := sIdx, sLim := sLim, sArr := sArr, sTbl := sTbl, sCand := sCand,
                sOff? := some sOff, sVal? := none, cmpKind := cmpKind, imm := 0, idx32 := false,
                headerOff := st, foundOff := foundOff, exitOff := exitOff
              }
            else none
          else none) = some d := by
        cases i2 <;> simp only at hchk <;> try cases hchk
        · exact ⟨3, _, _, _, Or.inr ⟨rfl, rfl⟩, hchk⟩
        · exact ⟨2, _, _, _, Or.inl ⟨rfl, rfl⟩, hchk⟩
      obtain ⟨cmpKind, sTbl, c2, foundPc, hbrCase, hchk⟩ := hbrSplit
      by_cases hFndLe : fn.entry.toNat ≤ foundPc.toNat
      rotate_left
      · simp [hFndLe] at hchk
      simp only [hFndLe, ↓reduceIte] at hchk
      obtain ⟨hcond, hEq⟩ := ite_some_eq_some hchk; subst hEq
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
        List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨⟨hPcs, hRegs⟩, hBds⟩, hDisj⟩, hDead⟩
      rcases hPcs with ⟨⟨⟨hFndLt, hBackEq⟩, hFSz⟩, hESz⟩
      rcases hRegs with ⟨heqTmp1, heqC2⟩; subst tTmp1; subst c2
      rcases hBds with ⟨⟨hIdxLt, hLimLt, hArrLt, hTblLt, hCandLt, hOffLt⟩, htTmpLt⟩
      rcases hDisj with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hILim, hIArr⟩, hITbl⟩, hICand⟩, hIOff⟩, hLimArr⟩,
        hLimTbl⟩, hLimCand⟩, hLimOff⟩, hArrTbl⟩, hArrCand⟩, hArrOff⟩, hTblCand⟩, hTblOff⟩,
        hCandOff⟩, htIdx⟩, htLim⟩, htArr⟩, htTbl⟩, htOff⟩
      refine ⟨hFSz, hESz, hIdxLt, hLimLt, hArrLt, hTblLt, hCandLt,
        (fun sO h => by cases h; exact hOffLt), (fun _ h => by cases h), ?_⟩
      intro pc hi mem hsz hhi hns hpc; dsimp only; intro h4 h1
      simp only [Option.isSome_some, ↓reduceIte] at h4 h1 ⊢
      have okT0 := slotOk_of_lt hns htTmpLt
      have okIdx0 := slotOk_of_lt hns hIdxLt
      have okOff0 := slotOk_of_lt hns hOffLt
      have okA0 : Frame.SlotOk hi a0 := by
        rcases indCommArg?_spec hmOff with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
      have okB0 : Frame.SlotOk hi b0 := by
        rcases indCommArg?_spec hmOff with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
      obtain ⟨st0, hpc1⟩ := ind_step_addM hwf hcode hs0 hpc (by omega) hsz hhi okT0 okA0 okB0
      have hAddV : getSlotD hi a0 + getSlotD hi b0 = getSlotD hi sOff + getSlotD hi sIdx := by
        rcases indCommArg?_spec hmOff with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · exact UInt64.add_comm ..
        · rfl
      let hi1 := Frame.set hi tTmp (getSlotD hi sOff + getSlotD hi sIdx) okT0 hhi
      have hsz1 : hi1.size = hi.size := Frame.set_size ..
      have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
      have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
      have st0' : LocalSteps P pc hi mem (pc + 1) hi1 mem := by simpa [hi1, hAddV] using st0
      have okC1 := slotOk_of_lt hns1 hCandLt
      have hArr1 : getSlotD hi1 sArr = getSlotD hi sArr := getSlotD_set_ne okT0 hhi htArr.symm
      have hTmp1 : getSlotD hi1 tTmp = getSlotD hi sOff + getSlotD hi sIdx :=
        getSlotD_set_same okT0 hhi
      have hfit4 : (indU32Addr (getSlotD hi1 sArr) (getSlotD hi1 tTmp)).toUSize.toNat + 3 <
          mem.size := by rw [hArr1, hTmp1]; exact indAddr4Ok_lt hsz h4
      obtain ⟨st1, hpc2⟩ := ind_step_ld4x hwf hcode hs1 hpc1 (by omega) hsz hhi1
        okC1 (slotOk_of_lt hns1 hArrLt) (slotOk_of_lt hns1 htTmpLt) hfit4
      let cand := ld4 mem (indU32Addr (getSlotD hi sArr)
        (getSlotD hi sOff + getSlotD hi sIdx)).toUSize (indAddr4Ok_lt hsz h4) hsz
      have hld4Eq : ld4 mem (indU32Addr (getSlotD hi1 sArr) (getSlotD hi1 tTmp)).toUSize
          hfit4 hsz = cand := ld4_off_congr (by rw [hArr1, hTmp1]) hfit4 _
      let hi2 := Frame.set hi1 sCand cand okC1 hhi1
      have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
      have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
      have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := by rw [hsz2]; exact hns
      have st1' : LocalSteps P (pc + 1) hi1 mem (pc + 1 + 1) hi2 mem := by
        simpa [hi2, hld4Eq] using st1
      have h2Cand : getSlotD hi2 sCand = cand := getSlotD_set_same okC1 hhi1
      have hpres2 : ∀ s : Slot, s ≠ sCand → s ≠ tTmp → getSlotD hi2 s = getSlotD hi s :=
        fun s hC hT => by rw [getSlotD_set_ne okC1 hhi1 hC, getSlotD_set_ne okT0 hhi hT]
      have h2Tbl : getSlotD hi2 sTbl = getSlotD hi sTbl := hpres2 sTbl hTblCand htTbl.symm
      have hfit1 : (getSlotD hi2 sTbl + getSlotD hi2 sCand).toUSize.toNat < mem.size := by
        rw [h2Tbl, h2Cand]; exact indAddr1Ok_lt hsz h1
      let v := ld1 mem (getSlotD hi sTbl + cand).toUSize (indAddr1Ok_lt hsz h1)
      have hld1Eq : ld1 mem (getSlotD hi2 sTbl + getSlotD hi2 sCand).toUSize hfit1 = v :=
        ld1_off_congr (by rw [h2Tbl, h2Cand]) hfit1 _
      have hst2 : LocalSteps P (pc + 1 + 1) hi2 mem
            (if indU8Hit cmpKind 0 v then foundPc.toUSize else pc + 1 + 1 + 1) hi2 mem ∧
          (pc + 1 + 1 + 1).toNat = fn.entry.toNat + (st + 3) := by
        rcases hbrCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨s2, hp3⟩ := ind_step_jvge hwf hcode hs2 hpc2 (by omega) hsz hhi2
            (slotOk_of_lt hns2 hTblLt) (slotOk_of_lt hns2 hCandLt) hfit1
          rw [hld1Eq] at s2; exact ⟨by simpa [indU8Hit] using s2, hp3⟩
        · obtain ⟨s2, hp3⟩ := ind_step_jvgt hwf hcode hs2 hpc2 (by omega) hsz hhi2
            (slotOk_of_lt hns2 hTblLt) (slotOk_of_lt hns2 hCandLt) hfit1
          rw [hld1Eq] at s2; exact ⟨by simpa [indU8Hit] using s2, hp3⟩
      obtain ⟨st2, hpc3⟩ := hst2
      by_cases hhit : indU8Hit cmpKind 0 v = true
      · simp only [hhit, ↓reduceIte] at st2
        have hhitG : indU8Hit cmpKind 0 (ld1 mem (getSlotD hi sTbl +
            ld4 mem (indU32Addr (getSlotD hi sArr) (getSlotD hi sOff + getSlotD hi sIdx)).toUSize
              (indAddr4Ok_lt hsz h4) hsz).toUSize (indAddr1Ok_lt hsz h1)) = true := hhit
        simp only [hhitG, ↓reduceIte]
        refine ⟨foundPc.toUSize, hi2, by rw [UInt32.toNat_toUSize]; omega,
          (st0'.trans st1').trans st2, hsz2, hpres2 sIdx hICand htIdx.symm, h2Cand,
          (fun _ h => by cases h), fun s _ _ hC _ hlv => hpres2 s hC (by
            intro heq; subst heq; rcases hDead with rfl | ⟨hf, _⟩
            · exact hC rfl
            · rw [hf] at hlv; cases hlv)⟩
      · have hhitF : indU8Hit cmpKind 0 v = false := Bool.eq_false_iff.mpr hhit
        simp only [hhitF, Bool.false_eq_true, ↓reduceIte] at st2
        have hhitGF : indU8Hit cmpKind 0 (ld1 mem (getSlotD hi sTbl +
            ld4 mem (indU32Addr (getSlotD hi sArr) (getSlotD hi sOff + getSlotD hi sIdx)).toUSize
              (indAddr4Ok_lt hsz h4) hsz).toUSize (indAddr1Ok_lt hsz h1)) = false := hhitF
        simp only [hhitGF, Bool.false_eq_true, ↓reduceIte]
        intro _
        have okI2 := slotOk_of_lt hns2 hIdxLt
        obtain ⟨st3, hpc4⟩ := ind_step_incjlt hwf hcode hs3 hpc3 (by omega) hsz hhi2
          okI2 (slotOk_of_lt hns2 hLimLt) hILim
        have h2Idx : getSlotD hi2 sIdx = getSlotD hi sIdx := hpres2 sIdx hICand htIdx.symm
        have h2Lim : getSlotD hi2 sLim = getSlotD hi sLim := hpres2 sLim hLimCand htLim.symm
        rw [h2Idx, h2Lim] at st3
        let hi3 := Frame.set hi2 sIdx (getSlotD hi sIdx + 1) okI2 hhi2
        have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
        have hpres3 : ∀ s : Slot, s ≠ sIdx → s ≠ sCand → s ≠ tTmp →
            getSlotD hi3 s = getSlotD hi s := fun s hI hC hT => by
          rw [getSlotD_set_ne okI2 hhi2 hI, hpres2 s hC hT]
        refine ⟨if getSlotD hi sIdx + 1 < getSlotD hi sLim then backPc.toUSize
            else pc + 1 + 1 + 1 + 1, hi3, ?_, ((st0'.trans st1').trans st2).trans st3, hsz3,
          getSlotD_set_same okI2 hhi2,
          by rw [getSlotD_set_ne okI2 hhi2 hICand.symm, h2Cand],
          hpres3 sLim hILim.symm hLimCand htLim.symm,
          hpres3 sArr hIArr.symm hArrCand htArr.symm,
          hpres3 sTbl hITbl.symm hTblCand htTbl.symm,
          (fun sO h => by cases h; exact hpres3 sOff hIOff.symm hCandOff.symm htOff.symm),
          (fun _ h => by cases h),
          fun s _ hI hC _ hlv => hpres3 s hI hC (by
            intro heq; subst heq; rcases hDead with rfl | ⟨hf, he⟩
            · exact hC rfl
            · rcases hlv with h | h
              · rw [hf] at h; cases h
              · rw [he] at h; cases h)⟩
        by_cases hlt : getSlotD hi sIdx + 1 < getSlotD hi sLim
        · simp [hlt, UInt32.toNat_toUSize, hBackEq]
        · simp [hlt, hpc4]

private theorem getSlotD_indSetSz (sz : Nat) (hhi : sz < USize.size) (b : ByteArray)
    (hb : b.size = sz) (s : Slot) (v : UInt64) (hs : s.toNat * 8 + 7 < sz) (t : Slot) :
    getSlotD (indSetSz sz hhi b hb s v hs).1 t = if t = s then v else getSlotD b t := by
  have hok : Frame.SlotOk b s := by unfold Frame.SlotOk; rw [hb]; exact hs
  have hlt : b.size < USize.size := hb ▸ hhi
  by_cases h : t = s
  · subst h; simp only [indSetSz, ↓reduceIte]; exact getSlotD_set_same hok hlt
  · simp only [indSetSz, h, ↓reduceIte]; exact getSlotD_set_ne hok hlt h

public theorem checkIndU32U8At_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32U8Desc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndU32U8At fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndU32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  have hc := checkIndU32U8At_contract hwf hcode hchk
  have okIdx := indOk hns hc.sIdxLt
  have okLim := indOk hns hc.sLimLt
  have okArr := indOk hns hc.sArrLt
  have okTbl := indOk hns hc.sTblLt
  have okCand := indOk hns hc.sCandLt
  unfold execIndU32U8Hi at hexec; dsimp only at hexec
  simp only [hsz, okIdx, okLim, okArr, okTbl, okCand, ↓reduceDIte] at hexec
  let off : UInt64 := match d.sOff? with | none => 0 | some sO => getSlotD hi sO
  have hoffEq : (match d.sOff? with
      | none => some 0
      | some sO => if hO : sO.toNat * 8 + 7 < hi.size then some (Frame.get hi sO hO hhi) else none)
      = some off := by
    cases hsO : d.sOff? with
    | none => simp [off, hsO]
    | some sO =>
      have okO := indOk hns (hc.sOffLt sO hsO)
      simp [off, hsO, okO, getSlotD_eq okO hhi]
  change (match (match d.sOff? with
      | none => some 0
      | some sO => if hO : sO.toNat * 8 + 7 < hi.size then some (Frame.get hi sO hO hhi) else
        none) with
      | none => KernelLinOut.fallback hi mem | some _ => _) = _ at hexec
  rw [hoffEq] at hexec; dsimp only at hexec
  cases hcore : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind
      (Frame.get hi d.sArr okArr hhi) (Frame.get hi d.sTbl okTbl hhi) off
      (Frame.get hi d.sLim okLim hhi) d.imm mem hsz (Frame.get hi d.sIdx okIdx hhi) with
  | none => rw [hcore] at hexec; cases hexec
  | some res =>
    obtain ⟨found, iF, candF, vF⟩ := res
    rw [hcore] at hexec; dsimp only at hexec
    -- Prove induction on `n = lim.toNat - i.toNat` (using strong induction on `lim.toNat - i.toNat`
    -- + 1)
    have hloop : ∀ (n : Nat) (pcC : USize) (hiC : ByteArray),
        hiC.size = hi.size → pcC.toNat = fn.entry.toNat + d.headerOff →
        getSlotD hiC d.sLim = getSlotD hi d.sLim →
        getSlotD hiC d.sArr = getSlotD hi d.sArr →
        getSlotD hiC d.sTbl = getSlotD hi d.sTbl →
        (∀ sO, d.sOff? = some sO → getSlotD hiC sO = getSlotD hi sO) →
        (getSlotD hi d.sLim).toNat - (getSlotD hiC d.sIdx).toNat ≤ n →
        ∀ (fnd : Bool) (iR cR vR : UInt64),
        indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind (getSlotD hi d.sArr) (getSlotD hi d.sTbl)
          off (getSlotD hi d.sLim) d.imm mem hsz (getSlotD hiC d.sIdx) = some (fnd, iR, cR, vR) →
        ∃ pcEnd hiEnd,
          pcEnd.toNat = fn.entry.toNat + (if fnd then d.foundOff else d.exitOff) ∧
          LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
          getSlotD hiEnd d.sIdx = iR ∧ getSlotD hiEnd d.sCand = cR ∧
          (∀ sV, d.sVal? = some sV → getSlotD hiEnd sV = vR) ∧
          (∀ s : Slot, s.toNat < fn.numSlots.toNat → s ≠ d.sIdx → s ≠ d.sCand →
            d.sVal? ≠ some s →
            (liveIn.getD (if fnd then d.foundOff else d.exitOff) #[]).getD s.toNat false = true →
            getSlotD hiEnd s = getSlotD hiC s) := by
      intro n; refine Nat.strongRecOn n fun n ih => by
        intro pcC hiC hszC hpcC hLimC hArrC hTblC hOffC hle fnd iR cR vR hrun
        have hhiC : hiC.size < USize.size := by rw [hszC]; exact hhi
        have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := by rw [hszC]; exact hns
        have hoffC : (match d.sOff? with | none => 0 | some sO => getSlotD hiC sO) = off := by
          cases hsO : d.sOff? with
          | none => simp [off, hsO]
          | some sO => simp [off, hsO, hOffC sO hsO]
        conv at hrun => lhs; unfold indU32U8Core
        dsimp only at hrun
        by_cases h4 : indAddr4Ok mem.size.toUInt64
            (indU32Addr (getSlotD hi d.sArr)
              (if d.sOff?.isSome then off + getSlotD hiC d.sIdx else getSlotD hiC d.sIdx)) = true
        rotate_left
        · simp only [h4] at hrun; cases hrun
        simp only [h4, ↓reduceDIte] at hrun
        by_cases h1 : indAddr1Ok mem.size.toUInt64
            (getSlotD hi d.sTbl + ld4 mem (indU32Addr (getSlotD hi d.sArr)
              (if d.sOff?.isSome then off + getSlotD hiC d.sIdx else getSlotD hiC d.sIdx)).toUSize
              (indAddr4Ok_lt hsz h4) hsz) = true
        rotate_left
        · simp only [h1] at hrun; cases hrun
        simp only [h1, ↓reduceDIte] at hrun
        have h4C : indAddr4Ok mem.size.toUInt64
            (indU32Addr (getSlotD hiC d.sArr) (if d.sOff?.isSome then
              (match d.sOff? with | none => 0 | some sO => getSlotD hiC sO) + getSlotD hiC d.sIdx
              else getSlotD hiC d.sIdx)) = true := by rwa [hArrC, hoffC]
        let a4C := indU32Addr (getSlotD hiC d.sArr) (if d.sOff?.isSome then
          (match d.sOff? with | none => 0 | some sO => getSlotD hiC sO) + getSlotD hiC d.sIdx
          else getSlotD hiC d.sIdx)
        let a4H := indU32Addr (getSlotD hi d.sArr) (if d.sOff?.isSome then
          off + getSlotD hiC d.sIdx else getSlotD hiC d.sIdx)
        let candC := ld4 mem a4C.toUSize (indAddr4Ok_lt hsz h4C) hsz
        let candH := ld4 mem a4H.toUSize (indAddr4Ok_lt hsz h4) hsz
        have hld4Eq : candC = candH := ld4_off_congr (by dsimp only [a4C, a4H]; rw [hArrC,
          hoffC]) _ _
        have h1C : indAddr1Ok mem.size.toUInt64 (getSlotD hiC d.sTbl + candC) = true := by
          rwa [hTblC, hld4Eq]
        let vC := ld1 mem (getSlotD hiC d.sTbl + candC).toUSize (indAddr1Ok_lt hsz h1C)
        let vH := ld1 mem (getSlotD hi d.sTbl + candH).toUSize (indAddr1Ok_lt hsz h1)
        have hld1Eq : vC = vH := ld1_off_congr (by rw [hTblC, hld4Eq]) _ _
        have hst := hc.step1 pcC hiC mem hsz hhiC hnsC hpcC h4C h1C
        dsimp only at hst
        have hst' : (if indU8Hit d.cmpKind d.imm vH then
            ∃ pcN hiN, pcN.toNat = fn.entry.toNat + d.foundOff ∧
              LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hiC.size ∧
              getSlotD hiN d.sIdx = getSlotD hiC d.sIdx ∧ getSlotD hiN d.sCand = candH ∧
              (∀ sV, d.sVal? = some sV → getSlotD hiN sV = vH) ∧
              (∀ s : Slot, s.toNat < fn.numSlots.toNat → s ≠ d.sIdx → s ≠ d.sCand →
                d.sVal? ≠ some s → (liveIn.getD d.foundOff #[]).getD s.toNat false = true →
                getSlotD hiN s = getSlotD hiC s)
          else
            (if d.idx32 then getSlotD hiC d.sIdx < 0xffffffff
             else getSlotD hiC d.sIdx < 0xffffffffffffffff) →
            let i1 := getSlotD hiC d.sIdx + 1
            ∃ pcN hiN,
              pcN.toNat = fn.entry.toNat +
                (if i1 < getSlotD hiC d.sLim then d.headerOff else d.exitOff) ∧
              LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hiC.size ∧
              getSlotD hiN d.sIdx = i1 ∧ getSlotD hiN d.sCand = candH ∧
              getSlotD hiN d.sLim = getSlotD hiC d.sLim ∧
              getSlotD hiN d.sArr = getSlotD hiC d.sArr ∧
              getSlotD hiN d.sTbl = getSlotD hiC d.sTbl ∧
              (∀ sO, d.sOff? = some sO → getSlotD hiN sO = getSlotD hiC sO) ∧
              (∀ sV, d.sVal? = some sV → getSlotD hiN sV = vH) ∧
              (∀ s : Slot, s.toNat < fn.numSlots.toNat → s ≠ d.sIdx → s ≠ d.sCand →
                d.sVal? ≠ some s →
                ((liveIn.getD d.foundOff #[]).getD s.toNat false = true ∨
                 (liveIn.getD d.exitOff #[]).getD s.toNat false = true) →
                getSlotD hiN s = getSlotD hiC s)) := by
          rw [← hld1Eq, ← hld4Eq]; exact hst
        have hrun' : (if indU8Hit d.cmpKind d.imm vH then some (true, getSlotD hiC d.sIdx, candH,
          vH)
          else if hnw : (if d.idx32 then getSlotD hiC d.sIdx < 0xffffffff
                         else getSlotD hiC d.sIdx < 0xffffffffffffffff) then
            if getSlotD hiC d.sIdx + 1 < getSlotD hi d.sLim then
              indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind (getSlotD hi d.sArr) (getSlotD hi
                d.sTbl)
                off (getSlotD hi d.sLim) d.imm mem hsz (getSlotD hiC d.sIdx + 1)
            else some (false, getSlotD hiC d.sIdx + 1, candH, vH)
          else none) = some (fnd, iR, cR, vR) := hrun
        by_cases hhit : indU8Hit d.cmpKind d.imm vH = true
        · simp only [hhit, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun' hst'
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hrun'
          obtain ⟨pcN, hiN, hpcN, hstN, hszN, hrest⟩ := hst'
          exact ⟨pcN, hiN, hpcN, hstN, hszN.trans hszC, hrest⟩
        · have hhitF : indU8Hit d.cmpKind d.imm vH = false := Bool.eq_false_iff.mpr hhit
          simp only [hhitF, Bool.false_eq_true, ↓reduceIte] at hrun' hst'
          by_cases hnw : (if d.idx32 then getSlotD hiC d.sIdx < 0xffffffff
              else getSlotD hiC d.sIdx < 0xffffffffffffffff)
          rotate_left
          · simp only [hnw, ↓reduceDIte] at hrun'; cases hrun'
          simp only [hnw, ↓reduceDIte] at hrun'
          obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIN, hCN, hLN, hAN, hTN, hON, hVN, hPN⟩ := hst' hnw
          rw [hLimC] at hpcN
          by_cases hlt1 : getSlotD hiC d.sIdx + 1 < getSlotD hi d.sLim
          · simp only [hlt1, ↓reduceIte] at hrun' hpcN
            have hno : (getSlotD hiC d.sIdx).toNat + 1 < 2 ^ 64 := by
              cases hr : d.idx32 <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at hnw
              · have : (getSlotD hiC d.sIdx).toNat < 0xffffffffffffffff := hnw; omega
              · have : (getSlotD hiC d.sIdx).toNat < 0xffffffff := hnw; omega
            have hinc : (getSlotD hiC d.sIdx + 1).toNat = (getSlotD hiC d.sIdx).toNat + 1 := by
              rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
              exact Nat.mod_eq_of_lt hno
            have hltN : (getSlotD hiC d.sIdx + 1).toNat < (getSlotD hi d.sLim).toNat := hlt1
            obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hCE, hVE, hPE⟩ :=
              ih ((getSlotD hi d.sLim).toNat - (getSlotD hiC d.sIdx + 1).toNat) (by omega)
                pcN hiN (hszN.trans hszC) hpcN (hLN.trans hLimC) (hAN.trans hArrC) (hTN.trans hTblC)
                (fun sO h => (hON sO h).trans (hOffC sO h)) (by rw [hIN]; exact Nat.le_refl _)
                fnd iR cR vR (by rw [hIN]; exact hrun')
            exact ⟨pcE, hiE, hpcE, hst1.trans hst2, hszE, hIE, hCE, hVE,
              fun s hs hI hC hV hlv =>
                (hPE s hs hI hC hV hlv).trans (hPN s hs hI hC hV (by
                  cases fnd
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hlv; exact Or.inr hlv
                  · simp only [↓reduceIte] at hlv; exact Or.inl hlv))⟩
          · simp only [hlt1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun'
            simp only [hlt1, ↓reduceIte] at hpcN
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hrun'
            exact ⟨pcN, hiN, hpcN, hst1, hszN.trans hszC, hIN, hCN, hVN,
              fun s hs hI hC hV hlv => hPN s hs hI hC hV (Or.inr hlv)⟩
    have hcore' : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind (getSlotD hi d.sArr)
        (getSlotD hi d.sTbl) off (getSlotD hi d.sLim) d.imm mem hsz (getSlotD hi d.sIdx) =
        some (found, iF, candF, vF) := by
      simpa [getSlotD_eq okArr hhi, getSlotD_eq okTbl hhi, getSlotD_eq okLim hhi,
        getSlotD_eq okIdx hhi] using hcore
    obtain ⟨pcE, hiE, hpcE, hstE, hszE, hIE, hCE, hVE, hPE⟩ :=
      hloop ((getSlotD hi d.sLim).toNat - (getSlotD hi d.sIdx).toNat) pc hi rfl hpc rfl rfl rfl
        (fun _ _ => rfl) (Nat.le_refl _) found iF candF vF hcore'
    let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF okIdx
    let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sCand candF okCand
    have hLiveSz : (liveIn.getD (if found then d.foundOff else d.exitOff) #[]).size =
        fn.numSlots.toNat := by
      cases found
      · exact hc.eLiveSz
      · exact hc.fLiveSz
    cases hsV : d.sVal? with
    | none =>
      simp only [hsV, KernelLinOut.ok.injEq] at hexec
      obtain ⟨rfl, rfl, rfl⟩ := hexec
      refine ⟨rfl, pcE, hiE, hpcE, hstE,
        ind_frameLiveAgree_of_getSlotD hLiveSz
          (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
          (by rw [r2.2]; exact hns) (by rw [r2.2]; exact hhi) fun s hs hlv => ?_⟩
      simp only [getSlotD_indSetSz]
      by_cases hC : s = d.sCand
      · subst hC; simp only [↓reduceIte]; exact hCE
      · simp only [hC, ↓reduceIte]
        by_cases hI : s = d.sIdx
        · subst hI; simp only [↓reduceIte]; exact hIE
        · simp only [hI, ↓reduceIte]; exact hPE s hs hI hC (by simp [hsV]) hlv
    | some sV =>
      simp only [hsV] at hexec; split at hexec; rotate_left; cases hexec
      rename_i okV
      simp only [KernelLinOut.ok.injEq] at hexec
      obtain ⟨rfl, rfl, rfl⟩ := hexec
      let r3 := indSetSz hi.size hhi r2.1 r2.2 sV vF okV
      refine ⟨rfl, pcE, hiE, hpcE, hstE,
        ind_frameLiveAgree_of_getSlotD hLiveSz
          (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
          (by rw [r3.2]; exact hns) (by rw [r3.2]; exact hhi) fun s hs hlv => ?_⟩
      simp only [getSlotD_indSetSz]
      by_cases hV : s = sV
      · subst hV; simp only [↓reduceIte]; exact hVE s hsV
      · simp only [hV, ↓reduceIte]
        by_cases hC : s = d.sCand
        · subst hC; simp only [↓reduceIte]; exact hCE
        · simp only [hC, ↓reduceIte]
          by_cases hI : s = d.sIdx
          · subst hI; simp only [↓reduceIte]; exact hIE
          · simp only [hI, ↓reduceIte]; exact hPE s hs hI hC (by simp [hsV, Ne.symm hV]) hlv

/-! ## 3. Mode B1 (`i32_abs_i8_scan`) Soundness -/

public theorem indI32AbsScanCore_none_ne_fail {vb : UInt64} {mem : ByteArray}
    {hsz : mem.size < USize.size} {pR l32R lR sgR ixR voR : UInt64} :
    ∀ (f : Nat) (p l : UInt64),
      indI32AbsScanCore vb none mem hsz f p l ≠ some (.fail, pR, l32R, lR, sgR, ixR, voR)
  | 0, _, _, hc => by cases hc
  | f + 1, p, l, hc => by
    unfold indI32AbsScanCore at hc; dsimp only at hc
    split at hc; rotate_left; cases hc
    split at hc
    · split at hc; rotate_left; cases hc
      split at hc
      · exact indI32AbsScanCore_none_ne_fail f _ _ hc
      · cases hc
    · cases hc

private theorem indAbsScan_body12 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {st : Nat} {sP sVb sLit32 sLit sSign sIdx sVal sValOut sCmp a2 b2 a4 b4 a7 b7 : Slot}
    {contPc : UInt32} {pcC : USize} {hiC mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice) (hst12 : st + 12 < slice.size)
    (hsz : mem.size < USize.size) (hhiC : hiC.size < USize.size)
    (hnsC : fn.numSlots.toNat * 8 ≤ hiC.size) (hpcC : pcC.toNat = fn.entry.toNat + st)
    (hs0 : slice[st]? = some (.sext sLit sLit32 32 0xffffffffffffffff))
    (hs1 : slice[st + 1]? = some (.ashrI sSign sLit 63 0 0xffffffffffffffff))
    (hs2 : slice[st + 2]? = some (.xor sIdx a2 b2))
    (hs3 : slice[st + 3]? = some (.subM sIdx sIdx sSign 0xffffffffffffffff))
    (hs4 : slice[st + 4]? = some (.addM sIdx a4 b4 0xffffffffffffffff))
    (hs5 : slice[st + 5]? = some (.ld1 sVal sIdx 255))
    (hs6 : slice[st + 6]? = some (.sext sVal sVal 56 0xffffffffffffffff))
    (hs7 : slice[st + 7]? = some (.xor sVal a7 b7))
    (hs8 : slice[st + 8]? = some (.subM sValOut sVal sSign 0xffffffffffffffff))
    (hs9 : slice[st + 9]? = some (.addI sP sP 4 0xffffffffffffffff))
    (hs10 : slice[st + 10]? = some (.cmpI 6 sCmp sValOut 0 0))
    (hs11 : slice[st + 11]? = some (.jnz sCmp contPc))
    (hmVb : indCommArg? a4 b4 sIdx = some sVb)
    (hXor2 : (a2 = sLit ∧ b2 = sSign) ∨ (a2 = sSign ∧ b2 = sLit))
    (hXor7 : (a7 = sVal ∧ b7 = sSign) ∨ (a7 = sSign ∧ b7 = sVal))
    (hBds : sP.toNat < fn.numSlots.toNat ∧ sVb.toNat < fn.numSlots.toNat ∧
      sLit32.toNat < fn.numSlots.toNat ∧ sLit.toNat < fn.numSlots.toNat ∧
      sSign.toNat < fn.numSlots.toNat ∧ sIdx.toNat < fn.numSlots.toNat ∧
      sVal.toNat < fn.numSlots.toNat ∧ sValOut.toNat < fn.numSlots.toNat ∧
      sCmp.toNat < fn.numSlots.toNat)
    (hDisj : sP ≠ sLit32 ∧ sP ≠ sLit ∧ sP ≠ sSign ∧ sP ≠ sIdx ∧ sP ≠ sVal ∧ sP ≠ sValOut ∧
      sP ≠ sCmp ∧ sVb ≠ sLit ∧ sVb ≠ sSign ∧ sVb ≠ sIdx ∧
      sLit ≠ sLit32 ∧ sLit ≠ sSign ∧ sLit ≠ sIdx ∧ sLit ≠ sVal ∧ sLit ≠ sValOut ∧ sLit ≠ sCmp ∧
      sSign ≠ sIdx ∧ sSign ≠ sVal ∧ sSign ≠ sCmp ∧
      sIdx ≠ sLit32 ∧ sIdx ≠ sVal ∧ sIdx ≠ sValOut ∧ sIdx ≠ sCmp ∧
      sValOut ≠ sCmp ∧ sLit32 ≠ sCmp ∧ (sVal = sValOut ∨ (sVal ≠ sLit32 ∧ sVal ≠ sValOut)))
    (h1 : indAddr1Ok mem.size.toUInt64
      (getSlotD hiC sVb + ((indSext32 (getSlotD hiC sLit32) ^^^
        indAshr63 (indSext32 (getSlotD hiC sLit32))) -
        indAshr63 (indSext32 (getSlotD hiC sLit32)))) = true) :
    let lit := indSext32 (getSlotD hiC sLit32)
    let sign := indAshr63 lit
    let idx := getSlotD hiC sVb + ((lit ^^^ sign) - sign)
    let valOut := (indSext8 (ld1 mem idx.toUSize (indAddr1Ok_lt hsz h1)) ^^^ sign) - sign
    ∃ hi11 pc12,
      hi11.size = hiC.size ∧ pc12.toNat = fn.entry.toNat + (st + 12) ∧
      LocalSteps P pcC hiC mem (if indIsNeg64 valOut then contPc.toUSize else pc12) hi11 mem ∧
      getSlotD hi11 sP = getSlotD hiC sP + 4 ∧ getSlotD hi11 sValOut = valOut ∧
      getSlotD hi11 sLit = lit ∧ getSlotD hi11 sIdx = idx ∧
      (sSign ≠ sValOut → getSlotD hi11 sSign = sign) ∧
      (sLit32 ≠ sSign → sLit32 ≠ sValOut → getSlotD hi11 sLit32 = getSlotD hiC sLit32) ∧
      (∀ s : Slot, s ≠ sP → s ≠ sLit → s ≠ sSign → s ≠ sIdx → s ≠ sVal → s ≠ sValOut →
        s ≠ sCmp → getSlotD hi11 s = getSlotD hiC s) := by
  rcases hBds with ⟨hPLt, hVbLt, hL32Lt, hLitLt, hSignLt, hIdxLt, hValLt, hValOutLt, hCmpLt⟩
  rcases hDisj with ⟨hPL32, hPLit, hPSign, hPIdx, hPVal, hPVO, hPCmp, hVbLit, hVbSign, hVbIdx,
    hLitL32, hLitSign, hLitIdx, hLitVal, hLitVO, hLitCmp, hSignIdx, hSignVal, hSignCmp,
    hIdxL32, hIdxVal, hIdxVO, hIdxCmp, hVOCmp, hL32Cmp, hValEqOr⟩
  let lit := indSext32 (getSlotD hiC sLit32); let sign := indAshr63 lit
  let idx := getSlotD hiC sVb + ((lit ^^^ sign) - sign)
  let raw := ld1 mem idx.toUSize (indAddr1Ok_lt hsz h1)
  let sval := indSext8 raw; let valOut := (sval ^^^ sign) - sign
  have okLit0 := slotOk_of_lt hnsC hLitLt
  obtain ⟨st0, hpc1⟩ := ind_step_sext hwf hcode hs0 hpcC (by omega) hsz hhiC
    okLit0 (slotOk_of_lt hnsC hL32Lt)
  rw [ind_sext32_eq] at st0
  let hi1 := Frame.set hiC sLit lit okLit0 hhiC
  have hsz1 : hi1.size = hiC.size := Frame.set_size ..
  obtain ⟨hhi1, hns1⟩ := indMeta hsz1 hhiC hnsC
  have okSign1 := slotOk_of_lt hns1 hSignLt
  obtain ⟨st1, hpc2⟩ := ind_step_ashrI63 hwf hcode hs1 hpc1 (by omega) hsz hhi1
    okSign1 (slotOk_of_lt hns1 hLitLt)
  rw [getSlotD_set_same okLit0 hhiC] at st1
  let hi2 := Frame.set hi1 sSign sign okSign1 hhi1
  have hsz2 : hi2.size = hiC.size := (Frame.set_size ..).trans hsz1
  obtain ⟨hhi2, hns2⟩ := indMeta hsz2 hhiC hnsC
  have okIdx2 := slotOk_of_lt hns2 hIdxLt
  have okLit2 := slotOk_of_lt hns2 hLitLt; have okSign2 := slotOk_of_lt hns2 hSignLt
  have okA2 : Frame.SlotOk hi2 a2 := by rcases hXor2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have okB2 : Frame.SlotOk hi2 b2 := by rcases hXor2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  obtain ⟨st2, hpc3⟩ := ind_step_xor hwf hcode hs2 hpc2 (by omega) hsz hhi2 okIdx2 okA2 okB2
  have hLit2 : getSlotD hi2 sLit = lit := by
    rw [getSlotD_set_ne okSign1 hhi1 hLitSign, getSlotD_set_same okLit0 hhiC]
  have hSign2 : getSlotD hi2 sSign = sign := getSlotD_set_same okSign1 hhi1
  have hXor2V : getSlotD hi2 a2 ^^^ getSlotD hi2 b2 = lit ^^^ sign := by
    rcases hXor2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hLit2, hSign2]
    · rw [hLit2, hSign2, UInt64.xor_comm]
  rw [hXor2V] at st2
  let hi3 := Frame.set hi2 sIdx (lit ^^^ sign) okIdx2 hhi2
  have hsz3 : hi3.size = hiC.size := (Frame.set_size ..).trans hsz2
  obtain ⟨hhi3, hns3⟩ := indMeta hsz3 hhiC hnsC
  have okIdx3 := slotOk_of_lt hns3 hIdxLt
  obtain ⟨st3, hpc4⟩ := ind_step_subM hwf hcode hs3 hpc3 (by omega) hsz hhi3
    okIdx3 okIdx3 (slotOk_of_lt hns3 hSignLt)
  have hSign3 : getSlotD hi3 sSign = sign := by rw [getSlotD_set_ne okIdx2 hhi2 hSignIdx, hSign2]
  rw [getSlotD_set_same okIdx2 hhi2, hSign3] at st3
  let hi4 := Frame.set hi3 sIdx ((lit ^^^ sign) - sign) okIdx3 hhi3
  have hsz4 : hi4.size = hiC.size := (Frame.set_size ..).trans hsz3
  obtain ⟨hhi4, hns4⟩ := indMeta hsz4 hhiC hnsC
  have okIdx4 := slotOk_of_lt hns4 hIdxLt; have okVb4 := slotOk_of_lt hns4 hVbLt
  have okA4 : Frame.SlotOk hi4 a4 := by
    rcases indCommArg?_spec hmVb with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  have okB4 : Frame.SlotOk hi4 b4 := by
    rcases indCommArg?_spec hmVb with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  obtain ⟨st4, hpc5⟩ := ind_step_addM hwf hcode hs4 hpc4 (by omega) hsz hhi4 okIdx4 okA4 okB4
  have hVb4 : getSlotD hi4 sVb = getSlotD hiC sVb := by
    rw [getSlotD_set_ne okIdx3 hhi3 hVbIdx, getSlotD_set_ne okIdx2 hhi2 hVbIdx,
      getSlotD_set_ne okSign1 hhi1 hVbSign, getSlotD_set_ne okLit0 hhiC hVbLit]
  have hAdd4V : getSlotD hi4 a4 + getSlotD hi4 b4 = idx := by
    rcases indCommArg?_spec hmVb with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [getSlotD_set_same okIdx3 hhi3, hVb4, UInt64.add_comm]
    · rw [getSlotD_set_same okIdx3 hhi3, hVb4]
  rw [hAdd4V] at st4
  let hi5 := Frame.set hi4 sIdx idx okIdx4 hhi4
  have hsz5 : hi5.size = hiC.size := (Frame.set_size ..).trans hsz4
  obtain ⟨hhi5, hns5⟩ := indMeta hsz5 hhiC hnsC
  have okVal5 := slotOk_of_lt hns5 hValLt
  have hIdx5 : getSlotD hi5 sIdx = idx := getSlotD_set_same okIdx4 hhi4
  have hfit5 : (getSlotD hi5 sIdx).toUSize.toNat < mem.size := by
    rw [hIdx5]; exact indAddr1Ok_lt hsz h1
  obtain ⟨st5, hpc6⟩ := ind_step_ld1 hwf hcode hs5 hpc5 (by omega) hsz hhi5
    okVal5 (slotOk_of_lt hns5 hIdxLt) hfit5
  rw [ld1_off_congr (congrArg UInt64.toUSize hIdx5) hfit5 (indAddr1Ok_lt hsz h1)] at st5
  let hi6 := Frame.set hi5 sVal raw okVal5 hhi5
  have hsz6 : hi6.size = hiC.size := (Frame.set_size ..).trans hsz5
  obtain ⟨hhi6, hns6⟩ := indMeta hsz6 hhiC hnsC
  have okVal6 := slotOk_of_lt hns6 hValLt
  obtain ⟨st6, hpc7⟩ := ind_step_sext hwf hcode hs6 hpc6 (by omega) hsz hhi6 okVal6 okVal6
  rw [getSlotD_set_same okVal5 hhi5, ind_sext8_eq] at st6
  let hi7 := Frame.set hi6 sVal sval okVal6 hhi6
  have hsz7 : hi7.size = hiC.size := (Frame.set_size ..).trans hsz6
  obtain ⟨hhi7, hns7⟩ := indMeta hsz7 hhiC hnsC
  have okVal7 := slotOk_of_lt hns7 hValLt; have okSign7 := slotOk_of_lt hns7 hSignLt
  have okA7 : Frame.SlotOk hi7 a7 := by rcases hXor7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have okB7 : Frame.SlotOk hi7 b7 := by rcases hXor7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  obtain ⟨st7, hpc8⟩ := ind_step_xor hwf hcode hs7 hpc7 (by omega) hsz hhi7 okVal7 okA7 okB7
  have hSign7 : getSlotD hi7 sSign = sign := by
    rw [getSlotD_set_ne okVal6 hhi6 hSignVal, getSlotD_set_ne okVal5 hhi5 hSignVal,
      getSlotD_set_ne okIdx4 hhi4 hSignIdx, getSlotD_set_ne okIdx3 hhi3 hSignIdx, hSign3]
  have hXor7V : getSlotD hi7 a7 ^^^ getSlotD hi7 b7 = sval ^^^ sign := by
    rcases hXor7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [getSlotD_set_same okVal6 hhi6, hSign7]
    · rw [getSlotD_set_same okVal6 hhi6, hSign7, UInt64.xor_comm]
  rw [hXor7V] at st7
  let hi8 := Frame.set hi7 sVal (sval ^^^ sign) okVal7 hhi7
  have hsz8 : hi8.size = hiC.size := (Frame.set_size ..).trans hsz7
  obtain ⟨hhi8, hns8⟩ := indMeta hsz8 hhiC hnsC
  have okVO8 := slotOk_of_lt hns8 hValOutLt
  obtain ⟨st8, hpc9⟩ := ind_step_subM hwf hcode hs8 hpc8 (by omega) hsz hhi8
    okVO8 (slotOk_of_lt hns8 hValLt) (slotOk_of_lt hns8 hSignLt)
  have hSign8 : getSlotD hi8 sSign = sign := by rw [getSlotD_set_ne okVal7 hhi7 hSignVal, hSign7]
  rw [getSlotD_set_same okVal7 hhi7, hSign8] at st8
  let hi9 := Frame.set hi8 sValOut valOut okVO8 hhi8
  have hsz9 : hi9.size = hiC.size := (Frame.set_size ..).trans hsz8
  obtain ⟨hhi9, hns9⟩ := indMeta hsz9 hhiC hnsC
  have okP9 := slotOk_of_lt hns9 hPLt
  obtain ⟨st9, hpc10⟩ := ind_step_addI hwf hcode hs9 hpc9 (by omega) hsz hhi9 okP9 okP9
  have hP9 : getSlotD hi9 sP = getSlotD hiC sP := by
    rw [getSlotD_set_ne okVO8 hhi8 hPVO, getSlotD_set_ne okVal7 hhi7 hPVal,
      getSlotD_set_ne okVal6 hhi6 hPVal, getSlotD_set_ne okVal5 hhi5 hPVal,
      getSlotD_set_ne okIdx4 hhi4 hPIdx, getSlotD_set_ne okIdx3 hhi3 hPIdx,
      getSlotD_set_ne okIdx2 hhi2 hPIdx, getSlotD_set_ne okSign1 hhi1 hPSign,
      getSlotD_set_ne okLit0 hhiC hPLit]
  rw [hP9, ind_u64_and_allOnes] at st9
  let hi10 := Frame.set hi9 sP (getSlotD hiC sP + 4) okP9 hhi9
  have hsz10 : hi10.size = hiC.size := (Frame.set_size ..).trans hsz9
  obtain ⟨hhi10, hns10⟩ := indMeta hsz10 hhiC hnsC
  have okCmp10 := slotOk_of_lt hns10 hCmpLt
  obtain ⟨st10, hpc11⟩ := ind_step_cmpI hwf hcode hs10 hpc10 (by omega) hsz hhi10
    okCmp10 (slotOk_of_lt hns10 hValOutLt)
  have hVO10 : getSlotD hi10 sValOut = valOut := by
    rw [getSlotD_set_ne okP9 hhi9 hPVO.symm, getSlotD_set_same okVO8 hhi8]
  rw [hVO10] at st10
  let hi11 := Frame.set hi10 sCmp (VM.vmEvalCmp 6 0 valOut 0) okCmp10 hhi10
  have hsz11 : hi11.size = hiC.size := (Frame.set_size ..).trans hsz10
  obtain ⟨hhi11, hns11⟩ := indMeta hsz11 hhiC hnsC
  obtain ⟨st11, hpc12⟩ := ind_step_jnz hwf hcode hs11 hpc11 (by omega) hsz hhi11
    (slotOk_of_lt hns11 hCmpLt)
  rw [getSlotD_set_same okCmp10 hhi10, ind_vmEvalCmp_slt0] at st11
  refine ⟨hi11, _, hsz11, hpc12,
    ((((((((((st0.trans st1).trans st2).trans st3).trans st4).trans st5).trans
      st6).trans st7).trans st8).trans st9).trans st10).trans st11,
    by rw [getSlotD_set_ne okCmp10 hhi10 hPCmp, getSlotD_set_same okP9 hhi9],
    by rw [getSlotD_set_ne okCmp10 hhi10 hVOCmp, hVO10],
    by rw [getSlotD_set_ne okCmp10 hhi10 hLitCmp, getSlotD_set_ne okP9 hhi9 hPLit.symm,
        getSlotD_set_ne okVO8 hhi8 hLitVO, getSlotD_set_ne okVal7 hhi7 hLitVal,
        getSlotD_set_ne okVal6 hhi6 hLitVal, getSlotD_set_ne okVal5 hhi5 hLitVal,
        getSlotD_set_ne okIdx4 hhi4 hLitIdx, getSlotD_set_ne okIdx3 hhi3 hLitIdx,
        getSlotD_set_ne okIdx2 hhi2 hLitIdx, hLit2],
    by rw [getSlotD_set_ne okCmp10 hhi10 hIdxCmp, getSlotD_set_ne okP9 hhi9 hPIdx.symm,
        getSlotD_set_ne okVO8 hhi8 hIdxVO, getSlotD_set_ne okVal7 hhi7 hIdxVal,
        getSlotD_set_ne okVal6 hhi6 hIdxVal, getSlotD_set_ne okVal5 hhi5 hIdxVal, hIdx5],
    fun hne => by
      rw [getSlotD_set_ne okCmp10 hhi10 hSignCmp, getSlotD_set_ne okP9 hhi9 hPSign.symm,
        getSlotD_set_ne okVO8 hhi8 hne, hSign8],
    fun hS hVO => by
      have hV : sLit32 ≠ sVal := by rcases hValEqOr with rfl | ⟨h1', _⟩; exact hVO; exact h1'.symm
      rw [getSlotD_set_ne okCmp10 hhi10 hL32Cmp, getSlotD_set_ne okP9 hhi9 hPL32.symm,
        getSlotD_set_ne okVO8 hhi8 hVO, getSlotD_set_ne okVal7 hhi7 hV,
        getSlotD_set_ne okVal6 hhi6 hV, getSlotD_set_ne okVal5 hhi5 hV,
        getSlotD_set_ne okIdx4 hhi4 hIdxL32.symm, getSlotD_set_ne okIdx3 hhi3 hIdxL32.symm,
        getSlotD_set_ne okIdx2 hhi2 hIdxL32.symm, getSlotD_set_ne okSign1 hhi1 hS,
        getSlotD_set_ne okLit0 hhiC hLitL32.symm],
    fun s hP hL hSg hIx hV hVO hC => by
      rw [getSlotD_set_ne okCmp10 hhi10 hC, getSlotD_set_ne okP9 hhi9 hP,
        getSlotD_set_ne okVO8 hhi8 hVO, getSlotD_set_ne okVal7 hhi7 hV,
        getSlotD_set_ne okVal6 hhi6 hV, getSlotD_set_ne okVal5 hhi5 hV,
        getSlotD_set_ne okIdx4 hhi4 hIx, getSlotD_set_ne okIdx3 hhi3 hIx,
        getSlotD_set_ne okIdx2 hhi2 hIx, getSlotD_set_ne okSign1 hhi1 hSg,
        getSlotD_set_ne okLit0 hhiC hL]⟩

private theorem indAbsScan_contSpec {fn : FnInfo} {slice : Array Instr}
    {st : Nat} {sP sLit32 sLit : Slot} {contPc : UInt32}
    {sUnit? : Option Slot} {zeroOff failOff : Nat}
    (hContMatch :
      (let cOff := contPc.toNat - fn.entry.toNat
       if cOff + 4 < slice.size then
         match slice[cOff]?, slice[cOff + 1]?, slice[cOff + 2]?, slice[cOff + 3]? with
         | some (.negM sL32n sLitN 0xffffffffffffffff), some (.jeq aU bU failPc),
           some (.ld4 sL32l sPl 0xffffffff), some (.jneI sL32j 0 backPc) =>
           match indCommArg? aU bU sL32n with
           | some sUnit =>
             if sL32n == sLit32 && sLitN == sLit && sL32l == sLit32 && sPl == sP &&
                 sL32j == sLit32 && backPc.toNat == fn.entry.toNat + st &&
                 fn.entry.toNat ≤ failPc.toNat then
               some (some sUnit, cOff + 4, failPc.toNat - fn.entry.toNat)
             else none
           | none => none
         | some (.ld4 sL32l sPl 0xffffffff), some (.jneI sL32j 0 backPc), _, _ =>
           if sL32l == sLit32 && sPl == sP && sL32j == sLit32 &&
               backPc.toNat == fn.entry.toNat + st then
             some (none, cOff + 2, 0)
           else none
         | _, _, _, _ => none
       else if cOff + 2 < slice.size then
         match slice[cOff]?, slice[cOff + 1]? with
         | some (.ld4 sL32l sPl 0xffffffff), some (.jneI sL32j 0 backPc) =>
           if sL32l == sLit32 && sPl == sP && sL32j == sLit32 &&
               backPc.toNat == fn.entry.toNat + st then
             some (none, cOff + 2, 0)
           else none
         | _, _ => none
       else none) = some (sUnit?, zeroOff, failOff)) :
    (∀ sU, sUnit? = some sU →
      let cOff := contPc.toNat - fn.entry.toNat
      cOff + 4 < slice.size ∧ zeroOff = cOff + 4 ∧
      ∃ aU bU failPc backPc,
        slice[cOff]? = some (.negM sLit32 sLit 0xffffffffffffffff) ∧
        slice[cOff + 1]? = some (.jeq aU bU failPc) ∧
        slice[cOff + 2]? = some (.ld4 sLit32 sP 0xffffffff) ∧
        slice[cOff + 3]? = some (.jneI sLit32 0 backPc) ∧
        indCommArg? aU bU sLit32 = some sU ∧
        backPc.toNat = fn.entry.toNat + st ∧ fn.entry.toNat ≤ failPc.toNat ∧
        failOff = failPc.toNat - fn.entry.toNat) ∧
    (sUnit? = none →
      let cOff := contPc.toNat - fn.entry.toNat
      cOff + 2 < slice.size ∧ zeroOff = cOff + 2 ∧
      ∃ backPc,
        slice[cOff]? = some (.ld4 sLit32 sP 0xffffffff) ∧
        slice[cOff + 1]? = some (.jneI sLit32 0 backPc) ∧
        backPc.toNat = fn.entry.toNat + st) := by
  dsimp only at hContMatch
  constructor
  · intro sU hsU; subst hsU; split at hContMatch
    · rename_i hc4; split at hContMatch <;> try cases hContMatch
      · rename_i sL32n sLitN aU bU failPc sL32l sPl sL32j backPc hc0 hc1 hc2 hc3
        split at hContMatch <;> try cases hContMatch
        rename_i sU' hmU; obtain ⟨hcs, hEq⟩ := ite_some_eq_some hContMatch
        simp only [Prod.mk.injEq] at hEq
        obtain ⟨hUeq, rfl, rfl⟩ := hEq; injection hUeq with hUeq; subst sU'
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcs
        rcases hcs with ⟨⟨⟨⟨⟨⟨hsL32n, hsLitN⟩, hsL32l⟩, hsPl⟩, hsL32j⟩, hbk⟩, hfl⟩
        subst sL32n; subst sLitN; subst sL32l; subst sPl; subst sL32j
        exact ⟨hc4, rfl, aU, bU, failPc, backPc, hc0, hc1, hc2, hc3, hmU, hbk, hfl, rfl⟩
      · obtain ⟨_, hEq⟩ := ite_some_eq_some hContMatch; cases hEq
    · split at hContMatch; rotate_left; cases hContMatch
      split at hContMatch <;> try cases hContMatch
      obtain ⟨_, hEq⟩ := ite_some_eq_some hContMatch; cases hEq
  · intro hnone; subst hnone; split at hContMatch
    · rename_i hc4
      cases hc0 : slice[contPc.toNat - fn.entry.toNat]? with
      | none => rw [hc0] at hContMatch; cases hContMatch
      | some i0 =>
      cases hc1 : slice[contPc.toNat - fn.entry.toNat + 1]? with
      | none => rw [hc0, hc1] at hContMatch; cases i0 <;> simp at hContMatch
      | some i1 =>
      rw [hc0, hc1] at hContMatch
      cases i0 with
      | ld4 sL32l sPl m0 =>
        cases i1 with
        | jneI sL32j imm1 backPc =>
          by_cases hm0 : m0 = 0xffffffff
          · subst hm0; by_cases hm1 : imm1 = 0
            · subst hm1; obtain ⟨hcs, hEq⟩ := ite_some_eq_some hContMatch
              simp only [Prod.mk.injEq] at hEq; obtain ⟨_, rfl, _⟩ := hEq
              simp only [Bool.and_eq_true, beq_iff_eq] at hcs
              rcases hcs with ⟨⟨⟨hsL32l, hsPl⟩, hsL32j⟩, hbk⟩
              exact ⟨by omega, rfl, backPc, by rwa [← hsL32l, ← hsPl], by rwa [← hsL32j], hbk⟩
            · split at hContMatch <;> simp_all
          · split at hContMatch <;> simp_all
        | _ => simp at hContMatch
      | negM _ _ _ =>
        cases i1 <;> try (simp at hContMatch; done)
        split at hContMatch
        · split at hContMatch <;> try cases hContMatch
          obtain ⟨_, hEq⟩ := ite_some_eq_some hContMatch; cases hEq
        · simp_all
        · cases hContMatch
      | _ => simp at hContMatch
    · split at hContMatch; rotate_left; cases hContMatch
      rename_i hc2; split at hContMatch <;> try cases hContMatch
      rename_i sL32l sPl sL32j backPc hc0 hc1
      obtain ⟨hcs, hEq⟩ := ite_some_eq_some hContMatch
      simp only [Prod.mk.injEq] at hEq; obtain ⟨_, rfl, _⟩ := hEq
      simp only [Bool.and_eq_true, beq_iff_eq] at hcs
      rcases hcs with ⟨⟨⟨hsL32l, hsPl⟩, hsL32j⟩, hbk⟩
      exact ⟨hc2, rfl, backPc, by rwa [← hsL32l, ← hsPl], by rwa [← hsL32j], hbk⟩

private def indAbsExitOff (st zeroOff failOff : Nat) : IndAbsExit → Nat
  | .nonNeg => st + 12
  | .zero => zeroOff
  | .fail => failOff

private theorem execIndI32AbsScanHi_unpack {ns : UInt16}
    {sP sVb sLit32 sLit sSign sIdx sVal sValOut : Slot}
    {sUnit? : Option Slot} {st zeroOff failOff : Nat}
    {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size) (hns : ns.toNat * 8 ≤ hi.size)
    (okP : sP.toNat * 8 + 7 < hi.size) (okVb : sVb.toNat * 8 + 7 < hi.size)
    (okL32 : sLit32.toNat * 8 + 7 < hi.size) (okLit : sLit.toNat * 8 + 7 < hi.size)
    (okSign : sSign.toNat * 8 + 7 < hi.size) (okIdx : sIdx.toNat * 8 + 7 < hi.size)
    (okVO : sValOut.toNat * 8 + 7 < hi.size)
    (hULt : ∀ sU, sUnit? = some sU → sU.toNat < ns.toNat)
    (hexec : execIndI32AbsScanHi
      { sP := sP, sVb := sVb, sLit32 := sLit32, sLit := sLit, sSign := sSign, sIdx := sIdx,
        sVal := sVal, sValOut := sValOut, sUnit? := sUnit?, headerOff := st, nonNegOff := st + 12,
        zeroOff := zeroOff, failOff := failOff } hi mem hhi = .ok nextOff hi' mem') :
    ∃ ex pF lit32F litF signF idxF valOutF,
      indI32AbsScanCore (Frame.get hi sVb okVb hhi) (sUnit?.map (getSlotD hi)) mem hsz 65536
        (Frame.get hi sP okP hhi) (Frame.get hi sLit32 okL32 hhi) =
        some (ex, pF, lit32F, litF, signF, idxF, valOutF) ∧
      (let r1 := indSetSz hi.size hhi hi rfl sLit32 lit32F okL32
       let r2 := indSetSz hi.size hhi r1.1 r1.2 sLit litF okLit
       let r3 := indSetSz hi.size hhi r2.1 r2.2 sSign signF okSign
       let r4 := indSetSz hi.size hhi r3.1 r3.2 sIdx idxF okIdx
       let r5 := indSetSz hi.size hhi r4.1 r4.2 sValOut valOutF okVO
       let r6 := indSetSz hi.size hhi r5.1 r5.2 sP pF okP
       match ex with
       | .nonNeg => nextOff = st + 12 ∧ hi' = r6.1 ∧ mem' = mem
       | .zero => nextOff = zeroOff ∧
           hi' = (indSetSz hi.size hhi r6.1 r6.2 sLit32 lit32F okL32).1 ∧ mem' = mem
       | .fail => nextOff = failOff ∧
           hi' = (indSetSz hi.size hhi r6.1 r6.2 sLit32 lit32F okL32).1 ∧ mem' = mem) := by
  unfold execIndI32AbsScanHi at hexec; dsimp only at hexec
  simp only [hsz, okP, okVb, okL32, okLit, okSign, okIdx, okVO, ↓reduceDIte] at hexec
  revert hULt hexec; cases sUnit? with
  | none =>
    intro _ hexec; dsimp only at hexec
    split at hexec; · cases hexec
    rename_i _ ex pF lit32F litF signF idxF valOutF hc
    refine ⟨ex, pF, lit32F, litF, signF, idxF, valOutF, hc, ?_⟩
    cases ex with
    | nonNeg =>
      simp only [KernelLinOut.ok.injEq] at hexec
      exact ⟨hexec.1.symm, hexec.2.1.symm, hexec.2.2.symm⟩
    | zero =>
      simp only [KernelLinOut.ok.injEq] at hexec
      exact ⟨hexec.1.symm, hexec.2.1.symm, hexec.2.2.symm⟩
    | fail =>
      simp only [KernelLinOut.ok.injEq] at hexec
      exact ⟨hexec.1.symm, hexec.2.1.symm, hexec.2.2.symm⟩
  | some sU =>
    intro hULt hexec
    have okU := indOk hns (hULt sU rfl)
    simp only [okU, ↓reduceDIte] at hexec
    rw [← getSlotD_eq okU hhi] at hexec
    split at hexec; · cases hexec
    rename_i _ ex pF lit32F litF signF idxF valOutF hc
    refine ⟨ex, pF, lit32F, litF, signF, idxF, valOutF, hc, ?_⟩
    cases ex with
    | nonNeg =>
      simp only [KernelLinOut.ok.injEq] at hexec
      exact ⟨hexec.1.symm, hexec.2.1.symm, hexec.2.2.symm⟩
    | zero =>
      simp only [KernelLinOut.ok.injEq] at hexec
      exact ⟨hexec.1.symm, hexec.2.1.symm, hexec.2.2.symm⟩
    | fail =>
      simp only [KernelLinOut.ok.injEq] at hexec
      exact ⟨hexec.1.symm, hexec.2.1.symm, hexec.2.2.symm⟩

public theorem checkIndI32AbsScanAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndI32AbsScanDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndI32AbsScanAt fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndI32AbsScanHi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  unfold checkIndI32AbsScanAt at hchk; dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size || st + 12 ≥ slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size || st + 12 ≥ slice.size) = false := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    have hst12 : st + 12 < slice.size := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hpre; omega
    split at hchk <;> try cases hchk
    rename_i sLit sLit32 sSign sLit1 sIdx a2 b2 sIdx3d sIdx3a sSign3 sIdx4d a4 b4
      sVal sIdx5 sVal6d sVal6s sVal7d a7 b7 sValOut sVal8s sSign8 sP sP9 sCmp sValOut10 sCmp11
        contPc
      hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11
    split at hchk <;> try cases hchk
    rename_i sVb hmVb
    split at hchk; rotate_left; cases hchk
    rename_i hBodyRegs
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hBodyRegs
    rcases hBodyRegs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨heqL1, hXor2⟩, heqI3d⟩, heqI3a⟩, heqS3⟩, heqI4d⟩, heqI5⟩,
      heqV6d⟩, heqV6s⟩, heqV7d⟩, hXor7⟩, heqV8s⟩, heqS8⟩, heqP9⟩, heqVO10⟩, heqC11⟩, hContLe⟩
    subst sLit1; subst sIdx3d; subst sIdx3a; subst sSign3; subst sIdx4d; subst sIdx5
    subst sVal6d; subst sVal6s; subst sVal7d; subst sVal8s; subst sSign8
    subst sP9; subst sValOut10; subst sCmp11
    split at hchk <;> try cases hchk
    rename_i sUnit? zeroOff failOff hContMatch
    obtain ⟨hcond, hdEq⟩ := ite_some_eq_some hchk; subst hdEq
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨hUnitOk, hPcs⟩, hBds⟩, hDisj⟩, hDead⟩
    rcases hPcs with ⟨⟨hZrLt, hNnSz⟩, hZrSz⟩
    rcases hBds with ⟨hPLt, hVbLt, hL32Lt, hLitLt, hSignLt, hIdxLt, hValLt, hValOutLt, hCmpLt⟩
    rcases hDisj with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hPVb, hPL32⟩, hPLit⟩, hPSign⟩, hPIdx⟩, hPVal⟩,
      hPVO⟩, hPCmp⟩, hVbL32⟩, hVbLit⟩, hVbSign⟩, hVbIdx⟩, hVbVal⟩, hVbVO⟩, hVbCmp⟩,
      hLitL32⟩, hLitSign⟩, hLitIdx⟩, hLitVal⟩, hLitVO⟩, hLitCmp⟩,
      hSignIdx⟩, hSignVal⟩, hSignCmp⟩, hIdxL32⟩, hIdxVal⟩, hIdxVO⟩, hIdxCmp⟩,
      hVOCmp⟩, hL32Cmp⟩, hValEqOr⟩
    rcases hDead with ⟨⟨⟨hCmpNn, hCmpZr⟩, hCmpFl⟩, hValDead⟩
    have hContSpec := indAbsScan_contSpec hContMatch
    have okP := indOk hns hPLt; have okVb := indOk hns hVbLt; have okL32 := indOk hns hL32Lt
    have okLit := indOk hns hLitLt; have okSign := indOk hns hSignLt
    have okIdx := indOk hns hIdxLt; have okVO := indOk hns hValOutLt
    let unit? : Option UInt64 := sUnit?.map (getSlotD hi)
    have hULt : ∀ sU, sUnit? = some sU → sU.toNat < fn.numSlots.toNat := fun sU hsU => by
      rw [hsU] at hUnitOk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hUnitOk
      exact hUnitOk.1.1.1
    obtain ⟨ex, pF, lit32F, litF, signF, idxF, valOutF, hcore, hexecOut⟩ :=
      execIndI32AbsScanHi_unpack hsz hhi hns okP okVb okL32 okLit okSign okIdx okVO hULt hexec
    have hloop : ∀ (fuel : Nat) (pcC : USize) (hiC : ByteArray),
          hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
          getSlotD hiC sVb = getSlotD hi sVb →
          (∀ sU, sUnit? = some sU → getSlotD hiC sU = getSlotD hi sU) →
          ∀ (exR : IndAbsExit) (pR l32R lR sgR ixR voR : UInt64),
          indI32AbsScanCore (getSlotD hi sVb) unit? mem hsz fuel
            (getSlotD hiC sP) (getSlotD hiC sLit32) = some (exR, pR, l32R, lR, sgR, ixR, voR) →
          let exOff := indAbsExitOff st zeroOff failOff exR
          ∃ pcEnd hiEnd,
            pcEnd.toNat = fn.entry.toNat + exOff ∧
            LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
            getSlotD hiEnd sP = pR ∧ getSlotD hiEnd sLit = lR ∧ getSlotD hiEnd sIdx = ixR ∧
            (sSign ≠ sValOut → (exR = .nonNeg ∨ sSign ≠ sLit32) → getSlotD hiEnd sSign = sgR) ∧
            ((exR = .nonNeg ∨ sValOut ≠ sLit32) → getSlotD hiEnd sValOut = voR) ∧
            ((exR ≠ .nonNeg ∨ (sLit32 ≠ sSign ∧ sLit32 ≠ sValOut)) →
              getSlotD hiEnd sLit32 = l32R) ∧
            (∀ s : Slot, s.toNat < fn.numSlots.toNat →
              s ≠ sP → s ≠ sLit32 → s ≠ sLit → s ≠ sSign → s ≠ sIdx → s ≠ sValOut →
              (liveIn.getD exOff #[]).getD s.toNat false = true →
              getSlotD hiEnd s = getSlotD hiC s) := by
        intro fuel; induction fuel with
        | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; cases h
        | succ f ih =>
          intro pcC hiC hszC hpcC hVbC hUC exR pR l32R lR sgR ixR voR hrun
          obtain ⟨hhiC, hnsC⟩ := indMeta hszC hhi hns
          unfold indI32AbsScanCore at hrun; dsimp only at hrun
          split at hrun; rotate_left; cases hrun; rename_i h1
          have h1C : indAddr1Ok mem.size.toUInt64
              (getSlotD hiC sVb + ((indSext32 (getSlotD hiC sLit32) ^^^
                indAshr63 (indSext32 (getSlotD hiC sLit32))) -
                indAshr63 (indSext32 (getSlotD hiC sLit32)))) = true := by rwa [hVbC]
          obtain ⟨hi11, pc12, hsz11C, hpc12, h011, h11P, h11VO, h11Lit, h11Idx, h11Sign,
            h11L32, h11Pres⟩ := indAbsScan_body12 hwf hcode hst12 hsz hhiC hnsC hpcC
              hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hmVb hXor2 hXor7
              ⟨hPLt, hVbLt, hL32Lt, hLitLt, hSignLt, hIdxLt, hValLt, hValOutLt, hCmpLt⟩
              ⟨hPL32, hPLit, hPSign, hPIdx, hPVal, hPVO, hPCmp, hVbLit, hVbSign, hVbIdx,
                hLitL32, hLitSign, hLitIdx, hLitVal, hLitVO, hLitCmp, hSignIdx, hSignVal, hSignCmp,
                hIdxL32, hIdxVal, hIdxVO, hIdxCmp, hVOCmp, hL32Cmp, hValEqOr⟩ h1C
          have hsz11 : hi11.size = hi.size := hsz11C.trans hszC
          obtain ⟨hhi11, hns11⟩ := indMeta hsz11 hhi hns
          let p := getSlotD hiC sP; let lit := indSext32 (getSlotD hiC sLit32)
          let sign := indAshr63 lit
          let idx := getSlotD hi sVb + ((lit ^^^ sign) - sign)
          let raw := ld1 mem idx.toUSize (indAddr1Ok_lt hsz h1)
          let valOut := (indSext8 raw ^^^ sign) - sign
          have hIdxEq : getSlotD hiC sVb + ((lit ^^^ sign) - sign) = idx := by simp [idx, hVbC]
          have hVoEq : (indSext8 (ld1 mem (getSlotD hiC sVb + ((lit ^^^ sign) - sign)).toUSize
              (indAddr1Ok_lt hsz h1C)) ^^^ sign) - sign = valOut := by
            simp only [valOut, raw]
            rw [ld1_off_congr (congrArg UInt64.toUSize hIdxEq) (indAddr1Ok_lt hsz h1C)
              (indAddr1Ok_lt hsz h1)]
          rw [hVoEq] at h011 h11VO; rw [hIdxEq] at h11Idx
          have h11PresLive : ∀ s : Slot, s ≠ sP → s ≠ sLit32 → s ≠ sLit → s ≠ sSign →
              s ≠ sIdx → s ≠ sValOut →
              ((liveIn.getD (st + 12) #[]).getD s.toNat false = true ∨
               (liveIn.getD zeroOff #[]).getD s.toNat false = true ∨
               (sUnit?.isSome = true ∧ (liveIn.getD failOff #[]).getD s.toNat false = true)) →
              getSlotD hi11 s = getSlotD hiC s := fun s hP _ hL hSg hIx hVO hlv => by
            have hC : s ≠ sCmp := fun heq => by
              subst heq; rcases hlv with hl | hl | ⟨hIs, hl⟩
              · rw [hCmpNn] at hl; cases hl
              · rw [hCmpZr] at hl; cases hl
              · simp only [hIs, ↓reduceIte] at hCmpFl; rw [hCmpFl] at hl; cases hl
            have hV : s ≠ sVal := fun heq => by
              subst heq; rcases hValEqOr with rfl | _
              · exact hVO rfl
              · rcases hValDead with rfl | ⟨⟨h1', h2'⟩, h3'⟩
                · exact hVO rfl
                · rcases hlv with hl | hl | ⟨hIs, hl⟩
                  · rw [h1'] at hl; cases hl
                  · rw [h2'] at hl; cases hl
                  · simp only [hIs, ↓reduceIte] at h3'; rw [h3'] at hl; cases hl
            exact h11Pres s hP hL hSg hIx hV hVO hC
          have hrun0 : (if indIsNeg64 valOut = true then
              match unit? with
              | some unit =>
                if (unit == 0 - lit) = true then some (.fail, p + 4, 0 - lit, lit, sign, idx,
                  valOut)
                else if h4 : indAddr4Ok mem.size.toUInt64 (p + 4) = true then
                  let nxt := ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz h4) hsz
                  if (nxt != 0) = true then
                    indI32AbsScanCore (getSlotD hi sVb) unit? mem hsz f (p + 4) nxt
                  else some (.zero, p + 4, nxt, lit, sign, idx, valOut)
                else none
              | none =>
                if h4 : indAddr4Ok mem.size.toUInt64 (p + 4) = true then
                  let nxt := ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz h4) hsz
                  if (nxt != 0) = true then
                    indI32AbsScanCore (getSlotD hi sVb) none mem hsz f (p + 4) nxt
                  else some (.zero, p + 4, nxt, lit, sign, idx, valOut)
                else none
            else some (.nonNeg, p + 4, getSlotD hiC sLit32, lit, sign, idx, valOut)) =
              some (exR, pR, l32R, lR, sgR, ixR, voR) := hrun
          by_cases hneg : indIsNeg64 valOut = true
          · simp only [hneg, ↓reduceIte] at h011 hrun0
            have hpcCont : contPc.toUSize.toNat =
                fn.entry.toNat + (contPc.toNat - fn.entry.toNat) := by
              rw [UInt32.toNat_toUSize]; omega
            have h11Vb : getSlotD hi11 sVb = getSlotD hi sVb :=
              (h11Pres sVb hPVb.symm hVbLit hVbSign hVbIdx hVbVal hVbVO hVbCmp).trans hVbC
            -- Shared helper for the 2-op tail (`ld4 sLit32, sP; jneI sLit32, 0, backPc`)
            have hTail : ∀ (tOff : Nat) (pcT : USize) (hiT : ByteArray) (backPc : UInt32),
                tOff + 2 < slice.size → zeroOff = tOff + 2 →
                pcT.toNat = fn.entry.toNat + tOff → hiT.size = hi.size →
                LocalSteps P pcC hiC mem pcT hiT mem →
                slice[tOff]? = some (.ld4 sLit32 sP 0xffffffff) →
                slice[tOff + 1]? = some (.jneI sLit32 0 backPc) →
                backPc.toNat = fn.entry.toNat + st →
                getSlotD hiT sP = p + 4 → getSlotD hiT sLit = lit →
                getSlotD hiT sIdx = idx → getSlotD hiT sVb = getSlotD hi sVb →
                (sSign ≠ sValOut → sSign ≠ sLit32 → getSlotD hiT sSign = sign) →
                (sValOut ≠ sLit32 → getSlotD hiT sValOut = valOut) →
                (∀ sU, sUnit? = some sU → getSlotD hiT sU = getSlotD hi sU ∧ sU ≠ sLit32) →
                (∀ s : Slot, s ≠ sP → s ≠ sLit32 → s ≠ sLit → s ≠ sSign → s ≠ sIdx →
                  s ≠ sValOut →
                  ((liveIn.getD (st + 12) #[]).getD s.toNat false = true ∨
                   (liveIn.getD zeroOff #[]).getD s.toNat false = true ∨
                   (sUnit?.isSome = true ∧ (liveIn.getD failOff #[]).getD s.toNat false = true)) →
                  getSlotD hiT s = getSlotD hiC s) →
                (if h4 : indAddr4Ok mem.size.toUInt64 (p + 4) = true then
                  let nxt := ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz h4) hsz
                  if (nxt != 0) = true then
                    indI32AbsScanCore (getSlotD hi sVb) unit? mem hsz f (p + 4) nxt
                  else some (.zero, p + 4, nxt, lit, sign, idx, valOut)
                else none) = some (exR, pR, l32R, lR, sgR, ixR, voR) →
                ∃ pcEnd hiEnd,
                  pcEnd.toNat = fn.entry.toNat + indAbsExitOff st zeroOff failOff exR ∧
                  LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
                  getSlotD hiEnd sP = pR ∧ getSlotD hiEnd sLit = lR ∧ getSlotD hiEnd sIdx = ixR ∧
                  (sSign ≠ sValOut → (exR = .nonNeg ∨ sSign ≠ sLit32) → getSlotD hiEnd sSign =
                    sgR) ∧
                  ((exR = .nonNeg ∨ sValOut ≠ sLit32) → getSlotD hiEnd sValOut = voR) ∧
                  ((exR ≠ .nonNeg ∨ (sLit32 ≠ sSign ∧ sLit32 ≠ sValOut)) →
                    getSlotD hiEnd sLit32 = l32R) ∧
                  (∀ s : Slot, s.toNat < fn.numSlots.toNat →
                    s ≠ sP → s ≠ sLit32 → s ≠ sLit → s ≠ sSign → s ≠ sIdx → s ≠ sValOut →
                    (liveIn.getD (indAbsExitOff st zeroOff failOff exR) #[]).getD s.toNat false =
                      true → getSlotD hiEnd s = getSlotD hiC s) := by
              intro tOff pcT hiT backPc ht2 hzrEq hpcT hszT hstT ht0 ht1 hbk hTP hTLit hTIdx hTVb
                hTSg hTVO hTU hTPres htrun
              obtain ⟨hhiT, hnsT⟩ := indMeta hszT hhi hns
              split at htrun; rotate_left; cases htrun; rename_i h4
              dsimp only at htrun
              have okL32T := slotOk_of_lt hnsT hL32Lt
              have hfit4 : (getSlotD hiT sP).toUSize.toNat + 3 < mem.size := by
                rw [hTP]; exact indAddr4Ok_lt hsz h4
              obtain ⟨stt0, hpcT1⟩ := ind_step_ld4 hwf hcode ht0 hpcT (by omega) hsz hhiT
                okL32T (slotOk_of_lt hnsT hPLt) hfit4
              let nxt := ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz h4) hsz
              have htrun' : (if (nxt != 0) = true then
                  indI32AbsScanCore (getSlotD hi sVb) unit? mem hsz f (p + 4) nxt
                else some (.zero, p + 4, nxt, lit, sign, idx, valOut)) =
                  some (exR, pR, l32R, lR, sgR, ixR, voR) := htrun
              rw [ld4_off_congr (congrArg UInt64.toUSize hTP) hfit4 (indAddr4Ok_lt hsz h4)] at stt0
              let hiN := Frame.set hiT sLit32 nxt okL32T hhiT
              have hszN : hiN.size = hi.size := (Frame.set_size ..).trans hszT
              obtain ⟨hhiN, hnsN⟩ := indMeta hszN hhi hns
              obtain ⟨stt1, hpcT2⟩ := ind_step_jneI hwf hcode ht1 hpcT1 (by omega) hsz hhiN
                (slotOk_of_lt hnsN hL32Lt)
              rw [getSlotD_set_same okL32T hhiT] at stt1
              have hNP : getSlotD hiN sP = p + 4 := by rw [getSlotD_set_ne okL32T hhiT hPL32, hTP]
              have hNL32 : getSlotD hiN sLit32 = nxt := getSlotD_set_same okL32T hhiT
              by_cases hnz : (nxt != 0) = true
              · simp only [hnz, ↓reduceIte] at stt1 htrun'
                have hNVb : getSlotD hiN sVb = getSlotD hi sVb := by
                  rw [getSlotD_set_ne okL32T hhiT hVbL32, hTVb]
                have hNU : ∀ sU, sUnit? = some sU → getSlotD hiN sU = getSlotD hi sU :=
                  fun sU hsU => by
                  obtain ⟨h1', h2'⟩ := hTU sU hsU; rw [getSlotD_set_ne okL32T hhiT h2', h1']
                obtain ⟨pcE, hiE, hpcE, hstRest, hszE, hPE, hLE, hIxE, hSgE, hVOE, hL32E, hPrE⟩ :=
                  ih backPc.toUSize hiN hszN (by rw [UInt32.toNat_toUSize, hbk]) hNVb hNU
                    exR pR l32R lR sgR ixR voR (by rw [hNP, hNL32]; exact htrun')
                refine ⟨pcE, hiE, hpcE, ((hstT.trans stt0).trans stt1).trans hstRest,
                  hszE, hPE, hLE, hIxE, hSgE, hVOE, hL32E,
                  fun s hs hP hL32 hL hSg hIx hVO hlv =>
                    (hPrE s hs hP hL32 hL hSg hIx hVO (by cases exR <;> exact hlv)).trans (by
                      rw [getSlotD_set_ne okL32T hhiT hL32]
                      exact hTPres s hP hL32 hL hSg hIx hVO (by
                        cases exR with
                        | nonNeg => exact Or.inl hlv
                        | zero => exact Or.inr (Or.inl hlv)
                        | fail =>
                          cases hsU : sUnit? with
                          | none =>
                            simp only [unit?, hsU, Option.map_none] at htrun'
                            exact (indI32AbsScanCore_none_ne_fail f _ _ htrun').elim
                          | some _ => exact Or.inr (Or.inr ⟨by simp, hlv⟩)))⟩
              · have hnzF : (nxt != 0) = false := Bool.eq_false_iff.mpr hnz
                simp only [hnzF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                  Prod.mk.injEq] at stt1 htrun'
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := htrun'
                refine ⟨pcT + 1 + 1, hiN, by rw [hpcT2, indAbsExitOff, hzrEq],
                  (hstT.trans stt0).trans stt1,
                  hszN, hNP, by rw [getSlotD_set_ne okL32T hhiT hLitL32, hTLit],
                  by rw [getSlotD_set_ne okL32T hhiT hIdxL32, hTIdx],
                  fun h1' h2' => by
                    have hne : sSign ≠ sLit32 := by rcases h2' with h | h; cases h; exact h
                    rw [getSlotD_set_ne okL32T hhiT hne, hTSg h1' hne],
                  fun h1' => by
                    have hne : sValOut ≠ sLit32 := by rcases h1' with h | h; cases h; exact h
                    rw [getSlotD_set_ne okL32T hhiT hne, hTVO hne],
                  fun _ => hNL32,
                  fun s _ hP hL32 hL hSg hIx hVO hlv => by
                    rw [getSlotD_set_ne okL32T hhiT hL32]
                    exact hTPres s hP hL32 hL hSg hIx hVO (Or.inr (Or.inl hlv))⟩
            cases hsU : sUnit? with
            | some sU =>
              simp only [unit?, hsU, Option.map_some] at hrun0
              obtain ⟨hc4, hzrEq, aU, bU, failPc, backPc, hc0, hc1, hc2, hc3, hmU, hbk, hflLe,
                hflEq⟩ := hContSpec.1 sU hsU
              simp only [hsU, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
                Bool.and_true, indSlotNotIn, bne_iff_ne] at hUnitOk
              rcases hUnitOk with ⟨⟨⟨hULt, _⟩, _⟩, hUP, hUL32, hULit, hUSg, hUIx, hUV, hUVO, hUCmp⟩
              have okL32_11 := slotOk_of_lt hns11 hL32Lt
              obtain ⟨stc0, hpcC1⟩ := ind_step_negM hwf hcode hc0 hpcCont (by omega) hsz hhi11
                okL32_11 (slotOk_of_lt hns11 hLitLt)
              rw [h11Lit] at stc0
              let negLit := 0 - lit
              let hi12 := Frame.set hi11 sLit32 negLit okL32_11 hhi11
              have hsz12 : hi12.size = hi.size := (Frame.set_size ..).trans hsz11
              obtain ⟨hhi12, hns12⟩ := indMeta hsz12 hhi hns
              have okL32_12 := slotOk_of_lt hns12 hL32Lt; have okU_12 := slotOk_of_lt hns12 hULt
              have okAU : Frame.SlotOk hi12 aU := by
                rcases indCommArg?_spec hmU with ⟨ha, _, _⟩ | ⟨_, ha, _⟩ <;> rw [ha] <;> assumption
              have okBU : Frame.SlotOk hi12 bU := by
                rcases indCommArg?_spec hmU with ⟨_, hb, _⟩ | ⟨hb, _, _⟩ <;> rw [hb] <;> assumption
              obtain ⟨stc1, hpcC2⟩ :=
                ind_step_jeq hwf hcode hc1 hpcC1 (by omega) hsz hhi12 okAU okBU
              have h12U : getSlotD hi12 sU = getSlotD hi sU := by
                rw [getSlotD_set_ne okL32_11 hhi11 hUL32.symm,
                  h11Pres sU hUP.symm hULit.symm hUSg.symm hUIx.symm hUV.symm hUVO.symm hUCmp.symm,
                  hUC sU hsU]
              have hjeqV : (getSlotD hi12 aU == getSlotD hi12 bU) =
                  (getSlotD hi sU == negLit) := by
                rcases indCommArg?_spec hmU with ⟨ha, hb, _⟩ | ⟨hb, ha, _⟩
                · rw [ha, hb, getSlotD_set_same okL32_11 hhi11, h12U, u64_beq_comm]
                · rw [ha, hb, getSlotD_set_same okL32_11 hhi11, h12U]
              rw [hjeqV] at stc1
              have hrunU : (if (getSlotD hi sU == negLit) = true then
                  some (.fail, p + 4, negLit, lit, sign, idx, valOut)
                else if h4 : indAddr4Ok mem.size.toUInt64 (p + 4) = true then
                  let nxt := ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz h4) hsz
                  if (nxt != 0) = true then
                    indI32AbsScanCore (getSlotD hi sVb) unit? mem hsz f (p + 4) nxt
                  else some (.zero, p + 4, nxt, lit, sign, idx, valOut)
                else none) = some (exR, pR, l32R, lR, sgR, ixR, voR) := by
                simpa only [unit?, hsU, Option.map_some] using hrun0
              by_cases hfl : (getSlotD hi sU == negLit) = true
              · simp only [hfl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at stc1 hrunU
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hrunU
                refine ⟨failPc.toUSize, hi12,
                  by rw [UInt32.toNat_toUSize, indAbsExitOff, hflEq]; omega,
                  (h011.trans stc0).trans stc1, hsz12,
                  by rw [getSlotD_set_ne okL32_11 hhi11 hPL32, h11P],
                  by rw [getSlotD_set_ne okL32_11 hhi11 hLitL32, h11Lit],
                  by rw [getSlotD_set_ne okL32_11 hhi11 hIdxL32, h11Idx],
                  fun h1' h2' => by
                    have hne : sSign ≠ sLit32 := by rcases h2' with h | h; cases h; exact h
                    rw [getSlotD_set_ne okL32_11 hhi11 hne, h11Sign h1'],
                  fun h1' => by
                    have hne : sValOut ≠ sLit32 := by rcases h1' with h | h; cases h; exact h
                    rw [getSlotD_set_ne okL32_11 hhi11 hne, h11VO],
                  fun _ => getSlotD_set_same okL32_11 hhi11,
                  fun s _ hP hL32 hL hSg hIx hVO hlv => by
                    rw [getSlotD_set_ne okL32_11 hhi11 hL32]
                    exact h11PresLive s hP hL32 hL hSg hIx hVO (Or.inr (Or.inr ⟨by simp [hsU],
                      hlv⟩))⟩
              · have hflF : (getSlotD hi sU == negLit) = false := Bool.eq_false_iff.mpr hfl
                simp only [hflF, Bool.false_eq_true, ↓reduceIte] at stc1 hrunU
                exact hTail (contPc.toNat - fn.entry.toNat + 2) (contPc.toUSize + 1 + 1) hi12 backPc
                  (by omega) (by omega) hpcC2 hsz12 ((h011.trans stc0).trans stc1) hc2 hc3 hbk
                  (by rw [getSlotD_set_ne okL32_11 hhi11 hPL32, h11P])
                  (by rw [getSlotD_set_ne okL32_11 hhi11 hLitL32, h11Lit])
                  (by rw [getSlotD_set_ne okL32_11 hhi11 hIdxL32, h11Idx])
                  (by rw [getSlotD_set_ne okL32_11 hhi11 hVbL32, h11Vb])
                  (fun h1' h2' => by rw [getSlotD_set_ne okL32_11 hhi11 h2', h11Sign h1'])
                  (fun h1' => by rw [getSlotD_set_ne okL32_11 hhi11 h1', h11VO])
                  (fun sU' h' => by
                    rw [hsU] at h'; injection h' with h'; subst sU'; exact ⟨h12U, hUL32.symm⟩)
                  (fun s hP hL32 hL hSg hIx hVO hlv => by
                    rw [getSlotD_set_ne okL32_11 hhi11 hL32]
                    exact h11PresLive s hP hL32 hL hSg hIx hVO hlv)
                  hrunU
            | none =>
              simp only [unit?, hsU, Option.map_none] at hrun0
              obtain ⟨hc2, hzrEq, backPc, hc0, hc1, hbk⟩ := hContSpec.2 hsU
              exact hTail (contPc.toNat - fn.entry.toNat) contPc.toUSize hi11 backPc
                hc2 hzrEq hpcCont hsz11 h011 hc0 hc1 hbk h11P h11Lit h11Idx h11Vb
                (fun h1' _ => h11Sign h1') (fun _ => h11VO)
                (fun _ h => by rw [hsU] at h; cases h)
                (fun s hP hL32 hL hSg hIx hVO hlv => h11PresLive s hP hL32 hL hSg hIx hVO hlv)
                (by simpa only [unit?, hsU, Option.map_none] using hrun0)
          · have hnegF : indIsNeg64 valOut = false := Bool.eq_false_iff.mpr hneg
            simp only [hnegF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at hrun0 h011
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hrun0
            refine ⟨pc12, hi11, hpc12, h011, hsz11, h11P, h11Lit, h11Idx,
              fun h1' _ => h11Sign h1', fun _ => h11VO,
              fun h => by rcases h with hne | ⟨hS, hVO⟩; exact (hne rfl).elim; exact h11L32 hS hVO,
              fun s _ hP hL32 hL hSg hIx hVO hlv =>
                h11PresLive s hP hL32 hL hSg hIx hVO (Or.inl hlv)⟩
    have hcore' : indI32AbsScanCore (getSlotD hi sVb) unit? mem hsz 65536
        (getSlotD hi sP) (getSlotD hi sLit32) =
        some (ex, pF, lit32F, litF, signF, idxF, valOutF) := by
      simpa [getSlotD_eq okVb hhi, getSlotD_eq okP hhi, getSlotD_eq okL32 hhi] using hcore
    obtain ⟨pcE, hiE, hpcE, hstE, hszE, hPE, hLE, hIxE, hSgE, hVOE, hL32E, hPrE⟩ :=
      hloop 65536 pc hi rfl hpc rfl (fun _ _ => rfl) ex pF lit32F litF signF idxF valOutF hcore'
    let r1 := indSetSz hi.size hhi hi rfl sLit32 lit32F okL32
    let r2 := indSetSz hi.size hhi r1.1 r1.2 sLit litF okLit
    let r3 := indSetSz hi.size hhi r2.1 r2.2 sSign signF okSign
    let r4 := indSetSz hi.size hhi r3.1 r3.2 sIdx idxF okIdx
    let r5 := indSetSz hi.size hhi r4.1 r4.2 sValOut valOutF okVO
    let r6 := indSetSz hi.size hhi r5.1 r5.2 sP pF okP
    have hr6Slot : ∀ s : Slot,
        getSlotD r6.1 s =
          if s = sP then pF else if s = sValOut then valOutF else if s = sIdx then idxF
          else if s = sSign then signF else if s = sLit then litF
          else if s = sLit32 then lit32F else getSlotD hi s := fun s => by
      dsimp only [r6, r5, r4, r3, r2, r1, indSetSz]
      rw [getSlotD_set, getSlotD_set, getSlotD_set, getSlotD_set, getSlotD_set, getSlotD_set]
    have hExit7 : ∀ (exOff : Nat), ex ≠ .nonNeg →
        (liveIn.getD exOff #[]).size = fn.numSlots.toNat →
        (∀ s : Slot, s.toNat < fn.numSlots.toNat → s ≠ sP → s ≠ sLit32 → s ≠ sLit → s ≠ sSign →
          s ≠ sIdx → s ≠ sValOut → (liveIn.getD exOff #[]).getD s.toNat false = true →
          getSlotD hiE s = getSlotD hi s) →
        FrameLiveAgree fn.numSlots (liveIn.getD exOff #[]) hiE
          (indSetSz hi.size hhi r6.1 r6.2 sLit32 lit32F okL32).1 := fun exOff hne hSz hP' => by
      let r7 := indSetSz hi.size hhi r6.1 r6.2 sLit32 lit32F okL32
      refine ind_frameLiveAgree_of_getSlotD hSz (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
        (by rw [r7.2]; exact hns) (by rw [r7.2]; exact hhi) fun s hs hlv => ?_
      dsimp only [r7, indSetSz]; rw [getSlotD_set]
      by_cases hL32 : s = sLit32; · subst hL32; simp [hL32E (Or.inl hne)]
      simp only [hL32, ↓reduceIte]; rw [hr6Slot s]
      by_cases hP : s = sP; · subst hP; simp [hPE]
      simp only [hP, ↓reduceIte]
      by_cases hVO : s = sValOut; · subst hVO; simp [hVOE (Or.inr hL32)]
      simp only [hVO, ↓reduceIte]
      by_cases hIx : s = sIdx; · subst hIx; simp [hIxE]
      simp only [hIx, ↓reduceIte]
      by_cases hSg : s = sSign; · subst hSg; simp [hSgE hVO (Or.inr hL32)]
      simp only [hSg, ↓reduceIte]
      by_cases hL : s = sLit; · subst hL; simp [hLE]
      simp only [hL, hL32, ↓reduceIte]; exact hP' s hs hP hL32 hL hSg hIx hVO hlv
    cases ex with
    | nonNeg =>
      obtain ⟨hno, hhi'Eq, rfl⟩ := hexecOut; rw [hno, hhi'Eq]
      refine ⟨rfl, pcE, hiE, hpcE, hstE,
        ind_frameLiveAgree_of_getSlotD hNnSz (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
          (by rw [r6.2]; exact hns) (by rw [r6.2]; exact hhi) fun s hs hlv => ?_⟩
      rw [hr6Slot s]
      by_cases hP : s = sP; · subst hP; simp [hPE]
      simp only [hP, ↓reduceIte]
      by_cases hVO : s = sValOut; · subst hVO; simp [hVOE (Or.inl rfl)]
      simp only [hVO, ↓reduceIte]
      by_cases hIx : s = sIdx; · subst hIx; simp [hIxE]
      simp only [hIx, ↓reduceIte]
      by_cases hSg : s = sSign; · subst hSg; simp [hSgE hVO (Or.inl rfl)]
      simp only [hSg, ↓reduceIte]
      by_cases hL : s = sLit; · subst hL; simp [hLE]
      simp only [hL, ↓reduceIte]
      by_cases hL32 : s = sLit32; · subst hL32; simp [hL32E (Or.inr ⟨hSg, hVO⟩)]
      simp only [hL32, ↓reduceIte]; exact hPrE s hs hP hL32 hL hSg hIx hVO hlv
    | zero =>
      obtain ⟨hno, hhi'Eq, rfl⟩ := hexecOut; rw [hno, hhi'Eq]
      exact ⟨rfl, pcE, hiE, hpcE, hstE, hExit7 zeroOff (by decide) hZrSz hPrE⟩
    | fail =>
      obtain ⟨hno, hhi'Eq, rfl⟩ := hexecOut; rw [hno, hhi'Eq]
      have hFlSz : (liveIn.getD failOff #[]).size = fn.numSlots.toNat := by
        cases hsU : sUnit? with
        | none =>
          simp only [unit?, hsU, Option.map_none] at hcore'
          exact (indI32AbsScanCore_none_ne_fail _ _ _ hcore').elim
        | some sU =>
          simp only [hsU, Bool.and_eq_true, beq_iff_eq] at hUnitOk; exact hUnitOk.1.2
      exact ⟨rfl, pcE, hiE, hpcE, hstE, hExit7 failOff (by decide) hFlSz hPrE⟩

/-! ## 4. Mode B2 (`i32_abs_clear`) Soundness -/

private theorem indAbsClearSafe_step_to {pEnd vb q q' : UInt64} {mem mem1 : ByteArray}
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (hlt : q < pEnd) (hmod : (pEnd.toNat - q.toNat) % 4 = 0)
    (hq4 : q.toUSize.toNat + 3 < mem.size) (hsafe : indAbsClearSafe pEnd vb q mem)
    (h1 : indAddr1Ok mem.size.toUInt64
      (vb + ((indSext32 (ld4 mem q.toUSize hq4 hsz) ^^^
        indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz))) -
        indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz)))) = true)
    (hq : q' = q + 4)
    (hm : mem1 = FastInterp.st1 mem
      (vb + ((indSext32 (ld4 mem q.toUSize hq4 hsz) ^^^
        indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz))) -
        indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz)))).toUSize 0
      (indAddr1Ok_lt hsz h1)) :
    indAbsClearSafe pEnd vb q' mem1 := by
  subst hq; rw [hm]; exact indAbsClearSafe_step hsz hend hlt hmod hq4 hsafe h1

private theorem indAbsClearExec_base {pEnd vb q : UInt64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (hmod : (pEnd.toNat - q.toNat) % 4 = 0) (hsafe : indAbsClearSafe pEnd vb q mem)
    (hnlt : ¬ q < pEnd) :
    indAbsClearExec pEnd vb q mem hsz hend hmod hsafe = mem := by
  conv => lhs; unfold indAbsClearExec
  simp [hnlt]

private theorem indAbsClearExec_step {pEnd vb q q' : UInt64} {mem mem1 : ByteArray}
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (hlt : q < pEnd) (hmod : (pEnd.toNat - q.toNat) % 4 = 0)
    (hq4 : q.toUSize.toNat + 3 < mem.size) (hsafe : indAbsClearSafe pEnd vb q mem)
    (h1 : indAddr1Ok mem.size.toUInt64
      (vb + ((indSext32 (ld4 mem q.toUSize hq4 hsz) ^^^
        indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz))) -
        indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz)))) = true)
    (hsz1 : mem1.size < USize.size) (hend1 : pEnd.toNat ≤ mem1.size)
    (hmod1 : (pEnd.toNat - q'.toNat) % 4 = 0) (hsafe1 : indAbsClearSafe pEnd vb q' mem1)
    (hq : q' = q + 4)
    (hm : mem1 = FastInterp.st1 mem
      (vb + ((indSext32 (ld4 mem q.toUSize hq4 hsz) ^^^
        indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz))) -
        indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz)))).toUSize 0
      (indAddr1Ok_lt hsz h1)) :
    indAbsClearExec pEnd vb q mem hsz hend hmod hsafe =
      indAbsClearExec pEnd vb q' mem1 hsz1 hend1 hmod1 hsafe1 := by
  subst hq; subst hm
  conv => lhs; unfold indAbsClearExec
  simp only [hlt, ↓reduceDIte]

public theorem checkIndI32AbsClearAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndI32AbsClearDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndI32AbsClearAt fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndI32AbsClearHi d hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  unfold checkIndI32AbsClearAt at hchk; dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size || st + 10 ≥ slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size || st + 10 ≥ slice.size) = false := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    have hst10 : st + 10 < slice.size := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hpre; omega
    split at hchk <;> try cases hchk
    rename_i t0 sP t1 t0' t2 t1' t3 a3 b3 t4 t3' t2' t5 a5 b5 tZ tZ' t5' sP8d sP8s a9 b9 backPc
      hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9
    split at hchk <;> try cases hchk
    rename_i sVb sEnd hmVb hmEnd
    split at hchk; rotate_left; cases hchk
    rename_i hcond
    simp only [Option.some.injEq] at hchk; subst hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      List.all_cons, List.all_nil, Bool.and_true, indSlotNotIn, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨hPcs, hRegs⟩, hBds⟩, hDisj⟩, hDead⟩
    rcases hPcs with ⟨hBackEq, hExSz⟩
    rcases hRegs with ⟨⟨⟨⟨⟨⟨⟨⟨heq0, heq1⟩, hXor3⟩, heq3⟩, heq2⟩, heqZ⟩, heq5⟩, heq8d⟩, heq8s⟩
    subst t0'; subst t1'; subst t3'; subst t2'; subst tZ'; subst t5'; subst sP8d; subst sP8s
    rcases hBds with ⟨⟨hPLt, hEndLt, hVbLt⟩, ht0Lt, ht1Lt, ht2Lt, ht3Lt, ht4Lt, ht5Lt, htZLt⟩
    rcases hDisj with ⟨⟨⟨⟨⟨⟨hPEnd, hPVb⟩, hEndVb⟩, ht21⟩, ht32⟩, htZ5⟩,
      ⟨ht0P, ht0E, ht0V⟩, ⟨ht1P, ht1E, ht1V⟩, ⟨ht2P, ht2E, ht2V⟩, ⟨ht3P, ht3E, ht3V⟩,
      ⟨ht4P, ht4E, ht4V⟩, ⟨ht5P, ht5E, ht5V⟩, ⟨htZP, htZE, htZV⟩⟩
    rcases hDead with ⟨ht0D, ht1D, ht2D, ht3D, ht4D, ht5D, htZD⟩
    have okP := indOk hns hPLt
    have okEnd := indOk hns hEndLt
    have okVb := indOk hns hVbLt
    unfold execIndI32AbsClearHi at hexec; dsimp only at hexec
    simp only [hsz, okP, okEnd, okVb, ↓reduceDIte] at hexec
    split at hexec; rotate_left; cases hexec
    rename_i hord
    split at hexec; rotate_left; cases hexec
    rename_i hchkClr
    simp only [KernelLinOut.ok.injEq] at hexec
    obtain ⟨rfl, rfl, rfl⟩ := hexec
    have hordP : getSlotD hi sP < getSlotD hi sEnd ∧ (getSlotD hi sEnd).toNat ≤ mem.size ∧
        ((getSlotD hi sEnd).toNat - (getSlotD hi sP).toNat) % 4 = 0 := by
      have husz : USize.size ≤ 2 ^ 64 := USize.size_le
      have hszNat : mem.size.toUInt64.toNat = mem.size := by
        rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hord
      rw [getSlotD_eq okP hhi, getSlotD_eq okEnd hhi]
      have hlt := hord.1.1; have hle := UInt64.le_of_lt hlt
      have hend : (Frame.get hi sEnd okEnd hhi).toNat ≤ mem.size := by
        have : (Frame.get hi sEnd okEnd hhi).toNat ≤ mem.size.toUInt64.toNat := hord.1.2; omega
      have hsub := UInt64.toNat_sub_of_le _ _ hle
      have hm4 : ((Frame.get hi sEnd okEnd hhi).toNat - (Frame.get hi sP okP hhi).toNat) % 4 =
        0 := by
        have heq := congrArg UInt64.toNat hord.2
        rw [UInt64.toNat_and, hsub] at heq
        change (((Frame.get hi sEnd okEnd hhi).toNat - (Frame.get hi sP okP hhi).toNat) &&&
          (2 ^ 2 - 1)) = 0 at heq
        rwa [Nat.and_two_pow_sub_one_eq_mod] at heq
      exact ⟨hlt, hend, hm4⟩
    -- Induction on `n = (pEnd.toNat - q.toNat) / 4` (with `n > 0` i.e. `q < pEnd`)
    have hloop : ∀ (n : Nat) (pcC : USize) (hiC memC : ByteArray)
        (hszC : memC.size = mem.size) (hhiSz : hiC.size = hi.size)
        (hpcC : pcC.toNat = fn.entry.toNat + st)
        (hEndC : getSlotD hiC sEnd = getSlotD hi sEnd)
        (hVbC : getSlotD hiC sVb = getSlotD hi sVb)
        (hltC : getSlotD hiC sP < getSlotD hi sEnd)
        (hmodC : ((getSlotD hi sEnd).toNat - (getSlotD hiC sP).toNat) % 4 = 0)
        (hn : (getSlotD hi sEnd).toNat - (getSlotD hiC sP).toNat = (n + 1) * 4)
        (hsafeC : indAbsClearSafe (getSlotD hi sEnd) (getSlotD hi sVb) (getSlotD hiC sP) memC),
        ∃ pcEnd hiEnd,
          pcEnd.toNat = fn.entry.toNat + (st + 10) ∧
          LocalSteps P pcC hiC memC pcEnd hiEnd
            (indAbsClearExec (getSlotD hi sEnd) (getSlotD hi sVb) (getSlotD hiC sP) memC
              (by rw [hszC]; exact hsz) (by rw [hszC]; exact hordP.2.1) hmodC hsafeC) ∧
          hiEnd.size = hi.size ∧
          getSlotD hiEnd sP = getSlotD hi sEnd ∧
          (∀ s : Slot, s ≠ sP → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 → s ≠ t4 → s ≠ t5 →
            s ≠ tZ → getSlotD hiEnd s = getSlotD hiC s) := by
      intro n; refine Nat.strongRecOn n fun n ih => by
        intro pcC hiC memC hszC hhiSz hpcC hEndC hVbC hltC hmodC hn hsafeC
        have hszM : memC.size < USize.size := by rw [hszC]; exact hsz
        have hhiC : hiC.size < USize.size := by rw [hhiSz]; exact hhi
        have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := by rw [hhiSz]; exact hns
        have hqUsz : (getSlotD hiC sP).toUSize.toNat = (getSlotD hiC sP).toNat := by
          have hltU : (getSlotD hiC sP).toNat < USize.size := by
            have : (getSlotD hiC sP).toNat < (getSlotD hi sEnd).toNat := hltC; omega
          rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hltU]
        have hq4 : (getSlotD hiC sP).toUSize.toNat + 3 < memC.size := by omega
        let raw := ld4 memC (getSlotD hiC sP).toUSize hq4 hszM
        let lit := indSext32 raw; let sign := indAshr63 lit
        let pa := getSlotD hi sVb + ((lit ^^^ sign) - sign)
        have h1 : indAddr1Ok memC.size.toUInt64 pa = true :=
          indAbsClearSafe_ok hszM (by rw [hszC]; exact hordP.2.1) hltC hmodC hq4 hsafeC
        have ok0 := slotOk_of_lt hnsC ht0Lt
        obtain ⟨st0, hpc1⟩ := ind_step_ld4 hwf hcode hs0 hpcC (by omega) hszM hhiC ok0
          (slotOk_of_lt hnsC hPLt) hq4
        let hi1 := Frame.set hiC t0 raw ok0 hhiC
        have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hhiSz
        have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
        have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
        have ok1_1 := slotOk_of_lt hns1 ht1Lt
        obtain ⟨st1, hpc2⟩ := ind_step_sext hwf hcode hs1 hpc1 (by omega) hszM hhi1 ok1_1
          (slotOk_of_lt hns1 ht0Lt)
        rw [getSlotD_set_same ok0 hhiC, ind_sext32_eq] at st1
        let hi2 := Frame.set hi1 t1 lit ok1_1 hhi1
        have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
        have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
        have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := by rw [hsz2]; exact hns
        have ok2_2 := slotOk_of_lt hns2 ht2Lt
        obtain ⟨st2, hpc3⟩ := ind_step_ashrI63 hwf hcode hs2 hpc2 (by omega) hszM hhi2 ok2_2
          (slotOk_of_lt hns2 ht1Lt)
        rw [getSlotD_set_same ok1_1 hhi1] at st2
        let hi3 := Frame.set hi2 t2 sign ok2_2 hhi2
        have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
        have hhi3 : hi3.size < USize.size := by rw [hsz3]; exact hhi
        have hns3 : fn.numSlots.toNat * 8 ≤ hi3.size := by rw [hsz3]; exact hns
        have ok3_3 := slotOk_of_lt hns3 ht3Lt; have ok1_3 := slotOk_of_lt hns3 ht1Lt
        have ok2_3 := slotOk_of_lt hns3 ht2Lt
        have okA3 : Frame.SlotOk hi3 a3 := by rcases hXor3 with ⟨rfl, rfl⟩ | ⟨rfl,
          rfl⟩ <;> assumption
        have okB3 : Frame.SlotOk hi3 b3 := by rcases hXor3 with ⟨rfl, rfl⟩ | ⟨rfl,
          rfl⟩ <;> assumption
        obtain ⟨st3, hpc4⟩ := ind_step_xor hwf hcode hs3 hpc3 (by omega) hszM hhi3 ok3_3 okA3 okB3
        have h3_1 : getSlotD hi3 t1 = lit := by
          rw [getSlotD_set_ne ok2_2 hhi2 ht21.symm, getSlotD_set_same ok1_1 hhi1]
        have h3_2 : getSlotD hi3 t2 = sign := getSlotD_set_same ok2_2 hhi2
        have hXor3V : getSlotD hi3 a3 ^^^ getSlotD hi3 b3 = lit ^^^ sign := by
          rcases hXor3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [h3_1, h3_2]
          · rw [h3_1, h3_2, UInt64.xor_comm]
        rw [hXor3V] at st3
        let hi4 := Frame.set hi3 t3 (lit ^^^ sign) ok3_3 hhi3
        have hsz4 : hi4.size = hi.size := (Frame.set_size ..).trans hsz3
        have hhi4 : hi4.size < USize.size := by rw [hsz4]; exact hhi
        have hns4 : fn.numSlots.toNat * 8 ≤ hi4.size := by rw [hsz4]; exact hns
        have ok4_4 := slotOk_of_lt hns4 ht4Lt
        obtain ⟨st4, hpc5⟩ := ind_step_subM hwf hcode hs4 hpc4 (by omega) hszM hhi4 ok4_4
          (slotOk_of_lt hns4 ht3Lt) (slotOk_of_lt hns4 ht2Lt)
        have h4_2 : getSlotD hi4 t2 = sign := by rw [getSlotD_set_ne ok3_3 hhi3 ht32.symm, h3_2]
        rw [getSlotD_set_same ok3_3 hhi3, h4_2] at st4
        let hi5 := Frame.set hi4 t4 ((lit ^^^ sign) - sign) ok4_4 hhi4
        have hsz5 : hi5.size = hi.size := (Frame.set_size ..).trans hsz4
        have hhi5 : hi5.size < USize.size := by rw [hsz5]; exact hhi
        have hns5 : fn.numSlots.toNat * 8 ≤ hi5.size := by rw [hsz5]; exact hns
        have ok5_5 := slotOk_of_lt hns5 ht5Lt; have ok4_5 := slotOk_of_lt hns5 ht4Lt
        have okVb_5 := slotOk_of_lt hns5 hVbLt
        have okA5 : Frame.SlotOk hi5 a5 := by
          rcases indCommArg?_spec hmVb with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
        have okB5 : Frame.SlotOk hi5 b5 := by
          rcases indCommArg?_spec hmVb with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
        obtain ⟨st5, hpc6⟩ :=
          ind_step_addM hwf hcode hs5 hpc5 (by omega) hszM hhi5 ok5_5 okA5 okB5
        have h5Vb : getSlotD hi5 sVb = getSlotD hi sVb := by
          rw [getSlotD_set_ne ok4_4 hhi4 ht4V, getSlotD_set_ne ok3_3 hhi3 ht3V,
            getSlotD_set_ne ok2_2 hhi2 ht2V, getSlotD_set_ne ok1_1 hhi1 ht1V,
            getSlotD_set_ne ok0 hhiC ht0V, hVbC]
        have hAdd5V : getSlotD hi5 a5 + getSlotD hi5 b5 = pa := by
          rcases indCommArg?_spec hmVb with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
          · rw [getSlotD_set_same ok4_4 hhi4, h5Vb, UInt64.add_comm]
          · rw [getSlotD_set_same ok4_4 hhi4, h5Vb]
        rw [hAdd5V] at st5
        let hi6 := Frame.set hi5 t5 pa ok5_5 hhi5
        have hsz6 : hi6.size = hi.size := (Frame.set_size ..).trans hsz5
        have hhi6 : hi6.size < USize.size := by rw [hsz6]; exact hhi
        have hns6 : fn.numSlots.toNat * 8 ≤ hi6.size := by rw [hsz6]; exact hns
        have okZ_6 := slotOk_of_lt hns6 htZLt
        obtain ⟨st6, hpc7⟩ := ind_step_movI hwf hcode hs6 hpc6 (by omega) hszM hhi6 okZ_6
        let hi7 := Frame.set hi6 tZ 0 okZ_6 hhi6
        have hsz7 : hi7.size = hi.size := (Frame.set_size ..).trans hsz6
        have hhi7 : hi7.size < USize.size := by rw [hsz7]; exact hhi
        have hns7 : fn.numSlots.toNat * 8 ≤ hi7.size := by rw [hsz7]; exact hns
        have h7_5 : getSlotD hi7 t5 = pa := by
          rw [getSlotD_set_ne okZ_6 hhi6 htZ5.symm, getSlotD_set_same ok5_5 hhi5]
        have h7_Z : getSlotD hi7 tZ = 0 := getSlotD_set_same okZ_6 hhi6
        have hfit7 : (getSlotD hi7 t5).toUSize.toNat < memC.size := by
          rw [h7_5]; exact indAddr1Ok_lt hszM h1
        obtain ⟨st7, hpc8⟩ := ind_step_st1 hwf hcode hs7 hpc7 (by omega) hszM hhi7
          (slotOk_of_lt hns7 htZLt) (slotOk_of_lt hns7 ht5Lt) hfit7
        let mem1 := FastInterp.st1 memC pa.toUSize 0 (indAddr1Ok_lt hszM h1)
        have hmem1Sz : mem1.size = mem.size := (Array.size_uset _).trans hszC
        have hszM1 : mem1.size < USize.size := by rw [hmem1Sz]; exact hsz
        rw [h7_Z,
          st1_off_congr (congrArg UInt64.toUSize h7_5) hfit7 (indAddr1Ok_lt hszM h1)] at st7
        have hpres7 : ∀ s : Slot, s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 → s ≠ t4 → s ≠ t5 →
            s ≠ tZ → getSlotD hi7 s = getSlotD hiC s := fun s h0 h1' h2 h3 h4 h5 hZ => by
          rw [getSlotD_set_ne okZ_6 hhi6 hZ, getSlotD_set_ne ok5_5 hhi5 h5,
            getSlotD_set_ne ok4_4 hhi4 h4, getSlotD_set_ne ok3_3 hhi3 h3,
            getSlotD_set_ne ok2_2 hhi2 h2, getSlotD_set_ne ok1_1 hhi1 h1',
            getSlotD_set_ne ok0 hhiC h0]
        have okP_7 := slotOk_of_lt hns7 hPLt
        obtain ⟨st8, hpc9⟩ := ind_step_addI hwf hcode hs8 hpc8 (by omega) hszM1 hhi7 okP_7 okP_7
        have h7P : getSlotD hi7 sP = getSlotD hiC sP :=
          hpres7 sP ht0P ht1P ht2P ht3P ht4P ht5P htZP
        rw [h7P, ind_u64_and_allOnes] at st8
        let hi8 := Frame.set hi7 sP (getSlotD hiC sP + 4) okP_7 hhi7
        have hsz8 : hi8.size = hi.size := (Frame.set_size ..).trans hsz7
        have hhi8 : hi8.size < USize.size := by rw [hsz8]; exact hhi
        have hns8 : fn.numSlots.toNat * 8 ≤ hi8.size := by rw [hsz8]; exact hns
        have okP_8 := slotOk_of_lt hns8 hPLt; have okEnd_8 := slotOk_of_lt hns8 hEndLt
        have okA9 : Frame.SlotOk hi8 a9 := by
          rcases indCommArg?_spec hmEnd with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
        have okB9 : Frame.SlotOk hi8 b9 := by
          rcases indCommArg?_spec hmEnd with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
        obtain ⟨st9, hpc10⟩ := ind_step_jne hwf hcode hs9 hpc9 (by omega) hszM1 hhi8 okA9 okB9
        have h8P : getSlotD hi8 sP = getSlotD hiC sP + 4 := getSlotD_set_same okP_7 hhi7
        have h8End : getSlotD hi8 sEnd = getSlotD hi sEnd := by
          rw [getSlotD_set_ne okP_7 hhi7 hPEnd.symm,
            hpres7 sEnd ht0E ht1E ht2E ht3E ht4E ht5E htZE, hEndC]
        have hstep4 : (getSlotD hiC sP + 4).toNat = (getSlotD hiC sP).toNat + 4 := by
          have := UInt64.lt_iff_toNat_lt.mp hltC
          have := (getSlotD hi sEnd).toNat_lt
          rw [UInt64.toNat_add, show (4 : UInt64).toNat = 4 from rfl]
          exact Nat.mod_eq_of_lt (by omega)
        have h09 : LocalSteps P pcC hiC memC
            (if getSlotD hi8 a9 != getSlotD hi8 b9 then backPc.toUSize
             else pcC + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi8 mem1 :=
          ((((((((st0.trans st1).trans st2).trans st3).trans st4).trans st5).trans st6).trans
            st7).trans st8).trans st9
        cases n with
        | zero =>
          have heqEnd : getSlotD hiC sP + 4 = getSlotD hi sEnd :=
            UInt64.toNat_inj.mp (by rw [hstep4]; omega)
          have hjneF : (getSlotD hi8 a9 != getSlotD hi8 b9) = false := by
            rcases indCommArg?_spec hmEnd with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
              simp [h8P, h8End, heqEnd]
          rw [hjneF] at h09; simp only [Bool.false_eq_true, ↓reduceIte] at h09
          have hsafeEnd : indAbsClearSafe (getSlotD hi sEnd) (getSlotD hi sVb)
              (getSlotD hi sEnd) mem1 :=
            indAbsClearSafe_step_to hszM (by rw [hszC]; exact hordP.2.1) hltC hmodC hq4 hsafeC h1
              heqEnd.symm rfl
          have hfin : indAbsClearExec (getSlotD hi sEnd) (getSlotD hi sVb) (getSlotD hiC sP) memC
              hszM (by rw [hszC]; exact hordP.2.1) hmodC hsafeC = mem1 :=
            (indAbsClearExec_step hszM (by rw [hszC]; exact hordP.2.1) hltC hmodC hq4 hsafeC h1
              hszM1 (by rw [hmem1Sz]; exact hordP.2.1) (by simp) hsafeEnd heqEnd.symm rfl).trans
              (indAbsClearExec_base hszM1 (by rw [hmem1Sz]; exact hordP.2.1) (by simp) hsafeEnd
                (UInt64.lt_irrefl _))
          rw [hfin]
          exact ⟨pcC + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, hi8, hpc10, h09, hsz8,
            h8P.trans heqEnd, fun s hP h0 h1' h2 h3 h4 h5 hZ => by
              rw [getSlotD_set_ne okP_7 hhi7 hP, hpres7 s h0 h1' h2 h3 h4 h5 hZ]⟩
        | succ m =>
          have hltNext : getSlotD hiC sP + 4 < getSlotD hi sEnd :=
            UInt64.lt_iff_toNat_lt.mpr (by rw [hstep4]; omega)
          have hneNext : getSlotD hiC sP + 4 ≠ getSlotD hi sEnd := fun heq => by
            rw [heq] at hltNext; exact UInt64.lt_irrefl _ hltNext
          have hjneT : (getSlotD hi8 a9 != getSlotD hi8 b9) = true := by
            rcases indCommArg?_spec hmEnd with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · simp [h8P, h8End, hneNext]
            · simp [h8P, h8End, hneNext.symm]
          rw [hjneT] at h09; simp only [↓reduceIte] at h09
          have h8Vb : getSlotD hi8 sVb = getSlotD hi sVb := by
            rw [getSlotD_set_ne okP_7 hhi7 hPVb.symm,
              hpres7 sVb ht0V ht1V ht2V ht3V ht4V ht5V htZV, hVbC]
          have hsafe8 : indAbsClearSafe (getSlotD hi sEnd) (getSlotD hi sVb)
              (getSlotD hi8 sP) mem1 :=
            indAbsClearSafe_step_to hszM (by rw [hszC]; exact hordP.2.1) hltC hmodC hq4 hsafeC h1
              h8P rfl
          have hstepUnf : indAbsClearExec (getSlotD hi sEnd) (getSlotD hi sVb) (getSlotD hiC sP)
              memC hszM (by rw [hszC]; exact hordP.2.1) hmodC hsafeC =
              indAbsClearExec (getSlotD hi sEnd) (getSlotD hi sVb) (getSlotD hi8 sP) mem1
                hszM1 (by rw [hmem1Sz]; exact hordP.2.1) (by rw [h8P, hstep4]; omega) hsafe8 :=
            indAbsClearExec_step hszM (by rw [hszC]; exact hordP.2.1) hltC hmodC hq4 hsafeC h1
              hszM1 (by rw [hmem1Sz]; exact hordP.2.1) (by rw [h8P, hstep4]; omega) hsafe8 h8P rfl
          obtain ⟨pcE, hiE, hpcE, hstRest, hszE, hPE, hPrE⟩ :=
            ih m (Nat.lt_succ_self m) backPc.toUSize hi8 mem1 hmem1Sz hsz8
              (by rw [UInt32.toNat_toUSize, hBackEq]) h8End h8Vb (by rw [h8P]; exact hltNext)
              (by rw [h8P, hstep4]; omega) (by rw [h8P, hstep4]; omega) hsafe8
          rw [hstepUnf]
          exact ⟨pcE, hiE, hpcE, h09.trans hstRest, hszE, hPE,
            fun s hP h0 h1' h2 h3 h4 h5 hZ =>
              (hPrE s hP h0 h1' h2 h3 h4 h5 hZ).trans
                (by rw [getSlotD_set_ne okP_7 hhi7 hP, hpres7 s h0 h1' h2 h3 h4 h5 hZ])⟩
    have hpos : 0 < (getSlotD hi sEnd).toNat - (getSlotD hi sP).toNat := by
      have : (getSlotD hi sP).toNat < (getSlotD hi sEnd).toNat := hordP.1; omega
    have hdiv : (getSlotD hi sEnd).toNat - (getSlotD hi sP).toNat =
        (((getSlotD hi sEnd).toNat - (getSlotD hi sP).toNat) / 4 - 1 + 1) * 4 := by omega
    have hOrdEnd : (Frame.get hi sEnd okEnd hhi).toNat ≤ mem.size := by
      rw [← getSlotD_eq okEnd hhi]; exact hordP.2.1
    have hOrdMod : ((Frame.get hi sEnd okEnd hhi).toNat - (Frame.get hi sP okP hhi).toNat) % 4 = 0
        := by
      rw [← getSlotD_eq okEnd hhi, ← getSlotD_eq okP hhi]; exact hordP.2.2
    have hsafeInit := indAbsClearSafe_init (Frame.get hi sP okP hhi) (Frame.get hi sEnd okEnd hhi)
      (Frame.get hi sVb okVb hhi) mem hsz hOrdEnd hOrdMod
      (by simpa [getSlotD_eq okEnd hhi, getSlotD_eq okP hhi] using hchkClr)
    have hsafeInit' : indAbsClearSafe (getSlotD hi sEnd) (getSlotD hi sVb) (getSlotD hi sP) mem :=
      by simpa [getSlotD_eq okEnd hhi, getSlotD_eq okVb hhi, getSlotD_eq okP hhi] using hsafeInit
    have hexEq : indAbsClearExec (Frame.get hi sEnd okEnd hhi) (Frame.get hi sVb okVb hhi)
        (Frame.get hi sP okP hhi) mem hsz hOrdEnd hOrdMod
        (indAbsClearSafe_init (Frame.get hi sP okP hhi) (Frame.get hi sEnd okEnd hhi)
          (Frame.get hi sVb okVb hhi) mem hsz hOrdEnd hOrdMod hchkClr) =
        indAbsClearExec (getSlotD hi sEnd) (getSlotD hi sVb) (getSlotD hi sP) mem
          hsz hordP.2.1 hordP.2.2 hsafeInit' := by
      have congr3 : ∀ {p1 p2 v1 v2 q1 q2 : UInt64} {he1 he2 hm1 hm2 hs1 hs2},
          p1 = p2 → v1 = v2 → q1 = q2 →
          indAbsClearExec p1 v1 q1 mem hsz he1 hm1 hs1 =
            indAbsClearExec p2 v2 q2 mem hsz he2 hm2 hs2 := by
        intro p1 p2 v1 v2 q1 q2 he1 he2 hm1 hm2 hs1 hs2 hp hv hq
        subst hp; subst hv; subst hq; rfl
      exact congr3 (getSlotD_eq okEnd hhi).symm (getSlotD_eq okVb hhi).symm
        (getSlotD_eq okP hhi).symm
    rw [hexEq]
    obtain ⟨pcE, hiE, hpcE, hstE, hszE, hPE, hPrE⟩ :=
      hloop _ pc hi mem rfl rfl hpc rfl rfl hordP.1 hordP.2.2 hdiv hsafeInit'
    let hiOut := Frame.set hi sP (Frame.get hi sEnd okEnd hhi) okP hhi
    have hszOut : hiOut.size = hi.size := Frame.set_size ..
    refine ⟨pcE, hiE, hpcE, hstE,
      ind_frameLiveAgree_of_getSlotD hExSz (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
        (by rw [hszOut]; exact hns) (by rw [hszOut]; exact hhi) fun s _ hlv => ?_⟩
    by_cases hP : s = sP
    · subst hP; rw [hPE, getSlotD_eq okEnd hhi, getSlotD_set_same okP hhi]
    · rw [getSlotD_set_ne okP hhi hP]
      have neD : ∀ t : Slot, (liveIn.getD (st + 10) #[]).getD t.toNat false = false → s ≠ t :=
        fun t ht heq => by subst heq; rw [ht] at hlv; cases hlv
      exact hPrE s hP (neD t0 ht0D) (neD t1 ht1D) (neD t2 ht2D) (neD t3 ht3D)
        (neD t4 ht4D) (neD t5 ht5D) (neD tZ htZD)

/-! ## 4b. Watch-Copy Memory Helpers -/

public theorem ind_usize_one : (1 : USize).toNat = 1 := by
  have := USize.le_size; change (USize.ofNat 1).toNat = 1
  rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]

public theorem ind_usize_four : (4 : USize).toNat = 4 := by
  have := USize.le_size; change (USize.ofNat 4).toNat = 4
  rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]

public theorem ind_usize_rem_sub1 {rem : USize} (h0 : ¬ (rem == 0) = true) :
    0 < rem.toNat ∧ (rem - 1).toNat = rem.toNat - 1 := by
  have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero fun hz => h0 (by
    rw [beq_iff_eq, ← @USize.ofNat_toNat rem, hz]; rfl)
  exact ⟨hpos, by
    rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, ind_usize_one]; exact hpos),
      ind_usize_one]⟩

private theorem u32_pack4_byte (b0 b1 b2 b3 : UInt8) :
    let w := b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24
    (w >>> UInt32.ofNat 0).toUInt8 = b0 ∧ (w >>> UInt32.ofNat 8).toUInt8 = b1 ∧
    (w >>> UInt32.ofNat 16).toUInt8 = b2 ∧ (w >>> UInt32.ofNat 24).toUInt8 = b3 := by
  have hbLt : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toNat.testBit k = false := fun b k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) hk))
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toNat.inj; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 8
    · simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_or,
        UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, show (UInt32.ofNat 0).toNat % 32 = 0 from rfl,
        show (UInt32.ofNat 8).toNat % 32 = 8 from rfl,
        show (UInt32.ofNat 16).toNat % 32 = 16 from rfl,
        show (UInt32.ofNat 24).toNat % 32 = 24 from rfl,
        show (8 : UInt32).toNat % 32 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
        show (24 : UInt32).toNat % 32 = 24 from rfl, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      simp [hk, show k < 32 by omega, show ¬ (8 ≤ k) by omega, show ¬ (16 ≤ k) by omega,
        show ¬ (24 ≤ k) by omega, show 8 ≤ 8 + k by omega, show ¬ (16 ≤ 8 + k) by omega,
        show ¬ (24 ≤ 8 + k) by omega, show 8 + k < 32 by omega, show 16 ≤ 16 + k by omega,
        show ¬ (24 ≤ 16 + k) by omega, show 16 + k < 32 by omega, show 8 ≤ 16 + k by omega,
        show 24 ≤ 24 + k by omega, show 24 + k < 32 by omega, show 8 ≤ 24 + k by omega,
        show 16 ≤ 24 + k by omega, hbLt b0 (8 + k) (by omega), hbLt b0 (16 + k) (by omega),
        hbLt b0 (24 + k) (by omega), hbLt b1 (16 + k - 8) (by omega),
        hbLt b1 (24 + k - 8) (by omega), hbLt b2 (24 + k - 16) (by omega)]
    · rw [hbLt _ k (by omega), hbLt _ k (by omega)]

public theorem st4_ld4_self (mem : ByteArray) (off : USize) (h4 : off.toNat + 3 < mem.size)
    (hsz : mem.size < USize.size) : st4 mem off (ld4 mem off h4 hsz) h4 hsz = mem := by
  unfold st4 ld4
  have hu32 : (mem.ugetUInt32LE off (by omega)).toUInt64.toUInt32 =
      mem.ugetUInt32LE off (by omega) := UInt32.toNat.inj (by
        rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt (UInt32.toNat_lt _)])
  rw [hu32]; apply ByteArray.ext; apply Array.ext
  · exact ByteArray.size_usetUInt32LE mem off _ (by omega)
  intro i hi1 hi2
  change (mem.usetUInt32LE off (mem.ugetUInt32LE off (by omega)) (by omega))[i]'hi1 = mem[i]'hi2
  rw [ByteArray.getElem_usetUInt32LE]
  split
  · rename_i hrg
    rw [ByteArray.ugetUInt32LE_eq_bytes mem off (by omega)]
    have hpack := u32_pack4_byte (mem[off.toNat]'(by omega)) (mem[off.toNat + 1]'(by omega))
      (mem[off.toNat + 2]'(by omega)) (mem[off.toNat + 3]'(by omega))
    have hcases : i = off.toNat ∨ i = off.toNat + 1 ∨ i = off.toNat + 2 ∨ i = off.toNat + 3 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simpa [Nat.sub_self] using hpack.1
    · simpa [Nat.add_sub_cancel_left] using hpack.2.1
    · simpa [Nat.add_sub_cancel_left] using hpack.2.2.1
    · simpa [Nat.add_sub_cancel_left] using hpack.2.2.2
  · rfl

public theorem indWatchCopyLoop_size (dstOff srcOff rem : USize) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfitD : dstOff.toNat + rem.toNat * 4 ≤ mem.size)
    (hfitS : srcOff.toNat + rem.toNat * 4 ≤ mem.size) :
    (indWatchCopyLoop dstOff srcOff rem mem hsz hfitD hfitS).size = mem.size := by
  unfold indWatchCopyLoop
  by_cases h0 : (rem == 0) = true
  · rw [dite_eq_left h0]
  · rw [dite_eq_right h0]; have ⟨hpos, _⟩ := ind_usize_rem_sub1 h0
    have hms : (st4 mem dstOff (ld4 mem srcOff (by omega) hsz) (by omega) hsz).size = mem.size := by
      unfold st4; exact ByteArray.size_usetUInt32LE ..
    exact (indWatchCopyLoop_size _ _ _ _ _ _ _).trans hms
termination_by rem.toNat
decreasing_by have := ind_usize_rem_sub1 h0; omega

public theorem indWatchCopyLoop_append1 (dstOff srcOff rem : USize) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfitD : dstOff.toNat + (rem.toNat + 1) * 4 ≤ mem.size)
    (hfitS : srcOff.toNat + (rem.toNat + 1) * 4 ≤ mem.size) (hlt : dstOff.toNat < srcOff.toNat)
    (hrem1 : (rem + 1).toNat = rem.toNat + 1)
    (hdEnd : (dstOff + rem * 4).toNat = dstOff.toNat + rem.toNat * 4)
    (hsEnd : (srcOff + rem * 4).toNat = srcOff.toNat + rem.toNat * 4) :
    let m1 := indWatchCopyLoop dstOff srcOff rem mem hsz (by omega) (by omega)
    have hsz1 : m1.size = mem.size := indWatchCopyLoop_size ..
    st4 m1 (dstOff + rem * 4) (ld4 mem (srcOff + rem * 4) (by rw [hsEnd]; omega) hsz)
      (by rw [hdEnd, hsz1]; omega) (hsz1 ▸ hsz) =
      indWatchCopyLoop dstOff srcOff (rem + 1) mem hsz (by rw [hrem1]; exact hfitD)
        (by rw [hrem1]; exact hfitS) := by
  have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
  have hne0 : ¬ (rem + 1 == 0) = true := fun h => by
    have := congrArg USize.toNat (beq_iff_eq.mp h); rw [hrem1] at this; simp at this
  have hsub1 : rem + 1 - 1 = rem := USize.toNat.inj (by
    rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, ind_usize_one, hrem1]; omega),
      hrem1, ind_usize_one]; omega)
  by_cases h0 : (rem == 0) = true
  · have hrem0 : rem = 0 := beq_iff_eq.mp h0; subst hrem0; dsimp only
    conv => lhs; arg 1; unfold indWatchCopyLoop; simp only [beq_self_eq_true, ↓reduceDIte]
    conv => rhs; unfold indWatchCopyLoop; rw [dite_eq_right hne0]
    have hrem10 : ((0 : USize) + 1 - 1 == 0) = true := by rw [hsub1]; rfl
    have htail : ∀ m hsz' hD' hS',
        indWatchCopyLoop (dstOff + 4) (srcOff + 4) ((0 : USize) + 1 - 1) m hsz' hD' hS' = m := by
      intros; unfold indWatchCopyLoop; rw [dite_eq_left hrem10]
    rw [htail]; simp
  · dsimp only
    have ⟨hpos, hsub⟩ := ind_usize_rem_sub1 h0
    have haddD : (dstOff + 4).toNat = dstOff.toNat + 4 := by
      rw [USize.toNat_add, ind_usize_four, Nat.mod_eq_of_lt (by omega)]
    have haddS : (srcOff + 4).toNat = srcOff.toNat + 4 := by
      rw [USize.toNat_add, ind_usize_four, Nat.mod_eq_of_lt (by omega)]
    let mem1 := st4 mem dstOff (ld4 mem srcOff (by omega) hsz) (by omega) hsz
    have hms : mem1.size = mem.size := by unfold mem1 st4; exact ByteArray.size_usetUInt32LE ..
    have hremEq : (rem - 1) + 1 = rem := USize.toNat.inj (by
      rw [USize.toNat_add, hsub, ind_usize_one, Nat.mod_eq_of_lt (by omega)]; omega)
    have hmul1 : ((rem - 1) * 4).toNat = (rem.toNat - 1) * 4 := by
      rw [USize.toNat_mul, hsub, ind_usize_four, Nat.mod_eq_of_lt (by omega)]
    have hdAssoc : dstOff + 4 + (rem - 1) * 4 = dstOff + rem * 4 := USize.toNat.inj (by
      rw [USize.toNat_add, haddD, hmul1, Nat.mod_eq_of_lt (by omega), hdEnd]; omega)
    have hsAssoc : srcOff + 4 + (rem - 1) * 4 = srcOff + rem * 4 := USize.toNat.inj (by
      rw [USize.toNat_add, haddS, hmul1, Nat.mod_eq_of_lt (by omega), hsEnd]; omega)
    have hld1 : ld4 mem1 (srcOff + 4 + (rem - 1) * 4) (by rw [hsAssoc, hms, hsEnd]; omega)
          (hms ▸ hsz) = ld4 mem (srcOff + rem * 4) (by rw [hsEnd]; omega) hsz := by
      have hb : ∀ j (hj : j < 4),
          mem1[(srcOff + 4 + (rem - 1) * 4).toNat + j]'(by rw [hms, hsAssoc, hsEnd]; omega) =
          mem[(srcOff + rem * 4).toNat + j]'(by rw [hsEnd]; omega) := fun j hj => by
        unfold mem1 st4; rw [ByteArray.getElem_usetUInt32LE]
        split; · rw [hsAssoc, hsEnd] at *; omega
        · have hge : ∀ a b (h : a = b) (ha : a < mem.size) (hb : b < mem.size),
              mem[a]'ha = mem[b]'hb := by intro a b h; subst h; intros; rfl
          exact hge _ _ (by rw [hsAssoc]) _ _
      unfold ld4; congr 1
      rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes]
      have h0b := hb 0 (by decide); simp only [Nat.add_zero] at h0b
      rw [h0b, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
    have hrec := indWatchCopyLoop_append1 (dstOff + 4) (srcOff + 4) (rem - 1) mem1 (hms ▸ hsz)
      (by rw [haddD, hsub, hms]; omega) (by rw [haddS, hsub, hms]; omega) (by omega)
      (by rw [hremEq, hsub]; omega) (by rw [hdAssoc, hdEnd, haddD, hsub]; omega)
      (by rw [hsAssoc, hsEnd, haddS, hsub]; omega)
    dsimp only at hrec
    conv => rhs; unfold indWatchCopyLoop; rw [dite_eq_right hne0]
    have hrhsEq : indWatchCopyLoop (dstOff + 4) (srcOff + 4) (rem + 1 - 1) mem1 (hms ▸ hsz)
        (by rw [haddD, hsub1, hms]; omega) (by rw [haddS, hsub1, hms]; omega) =
        indWatchCopyLoop (dstOff + 4) (srcOff + 4) ((rem - 1) + 1) mem1 (hms ▸ hsz)
        (by rw [hremEq, haddD, hms]; omega) (by rw [hremEq, haddS, hms]; omega) := by
      generalize hsub1 = h1'; generalize hremEq = h2'
      revert h1' h2'; rw [hsub1, hremEq]; intros; rfl
    rw [hrhsEq, ← hrec]
    conv => lhs; arg 1; unfold indWatchCopyLoop; rw [dite_eq_right h0]
    rw [← hld1]; exact st4_off_congr hdAssoc.symm _ _
termination_by rem.toNat
decreasing_by have := ind_usize_rem_sub1 h0; omega

public theorem checkIndI32AbsScanAt_watchSkip_none {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndI32AbsScanDesc}
    (h : checkIndI32AbsScanAt fn slice liveIn st = some d) : d.watchSkip? = none := by
  unfold checkIndI32AbsScanAt at h; dsimp only at h
  repeat (first | (split at h <;> try cases h) | (injection h with h; subst h; rfl) | rfl)

end LeanQbe.T.FastInterp
