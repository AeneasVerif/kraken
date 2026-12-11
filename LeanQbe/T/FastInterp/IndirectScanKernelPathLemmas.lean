/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.IndirectScanKernelBaseLemmas

/-!
# Soundness for Pointer-Chase & Union-Find Kernels (`IndirectScanKernelPathLemmas`)

Provides shared micro-step & disjoint-load lemmas and proves `LocalSteps` + `FrameLiveAgree`
soundness (`<= std3`) for `u32Chase`, `u32PathCompress`, and `u32PathCompress2`.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T
set_option autoImplicit false

/-! ## 1. Shared Micro-Step & Disjoint-Load Helpers -/

public theorem ext_step_st1 {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {pc : USize} {hi mem : ByteArray} {v a : Slot}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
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

public theorem ext_step_st4 {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {pc : USize} {hi mem : ByteArray} {v a : Slot}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.st4 v a)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hv : Frame.SlotOk hi v) (ha : Frame.SlotOk hi a)
    (hfit : (getSlotD hi a).toUSize.toNat + 3 < mem.size) :
    LocalSteps P pc hi mem (pc + 1) hi
        (st4 mem (getSlotD hi a).toUSize (getSlotD hi v) hfit hsz) ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hv, ha, fun _ _ => by rwa [← getSlotD_eq ha hhi]⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; simp only [dite_eq_ite, ite_self, ← getSlotD_eq hv hhi]
  rw [st4_off_congr (congrArg UInt64.toUSize (getSlotD_eq ha hhi).symm)
    (by rwa [← getSlotD_eq ha hhi]) hfit (hsz := hsz)]

public theorem ext_step_st4x {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {pc : USize} {hi mem : ByteArray} {v b i : Slot}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.st4x v b i 0)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hv : Frame.SlotOk hi v) (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hfit : (indU32Addr (getSlotD hi b) (getSlotD hi i)).toUSize.toNat + 3 < mem.size) :
    LocalSteps P pc hi mem (pc + 1) hi
        (st4 mem (indU32Addr (getSlotD hi b) (getSlotD hi i)).toUSize (getSlotD hi v) hfit hsz) ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  have haddr : Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< 2) + 0 =
      indU32Addr (getSlotD hi b) (getSlotD hi i) := by
    unfold indU32Addr; rw [← getSlotD_eq hb hhi, ← getSlotD_eq hiOk hhi, UInt64.add_zero]
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hv, hb, hiOk, fun _ _ _ => by rw [haddr]; exact hfit⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; simp only [dite_eq_ite, ite_self, ← getSlotD_eq hv hhi]
  rw [st4_off_congr (congrArg UInt64.toUSize haddr)
    (by rw [haddr]; exact hfit) hfit (hsz := hsz)]

public theorem ext_step_movI {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {pc : USize} {hi mem : ByteArray} {d : Slot} {imm : UInt64}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.movI d imm)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d imm hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  exact ⟨.one hlt hsz hhi hcd rfl hd rfl, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩

public theorem ext_step_lshrI {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {pc : USize} {hi mem : ByteArray} {d a : Slot} {sh : UInt8}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.lshrI d a sh)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a >>> sh.toUInt64) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha⟩ ?_, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]

public theorem ext_vmEvalCmp_ugt_ne0 (sh : UInt8) (a b : UInt64) :
    (VM.vmEvalCmp 4 sh a b != 0) = decide (b < a) := by
  unfold VM.vmEvalCmp
  simp only [show ¬ ((4 : UInt8) < 2) by decide, show (4 : UInt8) < 6 by decide, ↓reduceIte,
    show ((4 : UInt8) - 2 == 1 || (4 : UInt8) - 2 == 2) = true by decide,
    show ((4 : UInt8) &&& 1).toUInt64 = 0 by decide]
  by_cases h : b < a <;> simp [h] <;> decide

private theorem ext_vmEvalCmp_ult_eq_ugt (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 2 sh b a = VM.vmEvalCmp 4 sh a b := by
  unfold VM.vmEvalCmp
  simp only [show ¬ ((2 : UInt8) < 2) by decide, show (2 : UInt8) < 6 by decide,
    show ¬ ((4 : UInt8) < 2) by decide, show (4 : UInt8) < 6 by decide, ↓reduceIte,
    show ((2 : UInt8) - 2 == 1 || (2 : UInt8) - 2 == 2) = false by decide,
    show ((4 : UInt8) - 2 == 1 || (4 : UInt8) - 2 == 2) = true by decide,
    show ((2 : UInt8) &&& 1).toUInt64 = 0 by decide,
    show ((4 : UInt8) &&& 1).toUInt64 = 0 by decide, Bool.false_eq_true]

public theorem ext_step_cmpUgt {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {pc : USize} {hi mem : ByteArray} {d a b : Slot} {sh : UInt8}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.cmp 4 d a b sh) ∨ slice[off]? = some (.cmp 2 d b a sh))
    (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1)
        (Frame.set hi d (VM.vmEvalCmp 4 sh (getSlotD hi a) (getSlotD hi b)) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  rcases hins with h4 | h2
  · obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc h4; have h1 := (hcode (off + 1) hnext).1
    refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha, hb⟩ ?_,
      by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
    dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi]
  · obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc h2; have h1 := (hcode (off + 1) hnext).1
    refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, hb, ha⟩ ?_,
      by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
    dsimp only [vmStep0, VM.stepSafeAux]
    rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi, ext_vmEvalCmp_ult_eq_ugt]

public theorem ext_step_jslt8 {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {pc : USize} {hi mem : ByteArray} {a : Slot} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.jslt8 a tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (if (getSlotD hi a &&& 0x80) != 0 then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ha ?_, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]

private theorem ext_add1_mask32 {i lim : UInt64} (hlt : i < lim) (hlim : lim < 0xffffffff) :
    (i + 1) &&& 0xffffffff = i + 1 := by
  have h1 : i.toNat < lim.toNat := hlt
  have h2 : lim.toNat < (0xffffffff : UInt64).toNat := hlim
  have h3 : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := rfl
  have hadd := ind_u64_add1_toNat hlt
  apply UInt64.toNat.inj; rw [UInt64.toNat_and]
  change ((i + 1).toNat &&& (2 ^ 32 - 1)) = (i + 1).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

/-- Unified tail step for `extM_tail`. -/
public theorem ext_step_tail {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {tailOff exitOff : Nat} {sIdx sLim : Slot} {backPc : UInt32} {idx32 : Bool}
    {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (htail : extM_tail slice tailOff = some (sIdx, sLim, backPc, idx32, exitOff))
    (hexLt : exitOff < slice.size) (hpc : pc.toNat = fn.entry.toNat + tailOff)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hIdx : Frame.SlotOk hi sIdx) (hLim : Frame.SlotOk hi sLim) (hne : sIdx ≠ sLim)
    (hlt : getSlotD hi sIdx < getSlotD hi sLim)
    (hlimMax : getSlotD hi sLim < (if idx32 then 0xffffffff else 0xffffffffffffffff)) :
    let hi' := Frame.set hi sIdx (getSlotD hi sIdx + 1) hIdx hhi
    ∃ pcNext,
      LocalSteps P pc hi mem pcNext hi' mem ∧
      (if getSlotD hi sIdx + 1 < getSlotD hi sLim then pcNext = backPc.toUSize
       else pcNext.toNat = fn.entry.toNat + exitOff) := by
  rcases extM_tail_spec htail with ⟨rfl, rfl, hinc⟩ | ⟨rfl, rfl, hadd, hjult⟩
  · obtain ⟨st, hpc1⟩ := ind_step_incjlt hwf hcode hinc hpc hexLt hsz hhi hIdx hLim hne
    refine ⟨if getSlotD hi sIdx + 1 < getSlotD hi sLim then backPc.toUSize else pc + 1, st, ?_⟩
    split <;> simp [hpc1]
  · obtain ⟨st1, hpc1⟩ := ind_step_addI hwf hcode hadd hpc (by omega) hsz hhi hIdx hIdx
    have hmask : (getSlotD hi sIdx + 1) &&& 0xffffffff = getSlotD hi sIdx + 1 :=
      ext_add1_mask32 hlt (by simpa using hlimMax)
    rw [hmask] at st1
    let hi1 := Frame.set hi sIdx (getSlotD hi sIdx + 1) hIdx hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size ..
    have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
    have hIdx1 : Frame.SlotOk hi1 sIdx := by unfold Frame.SlotOk; rw [hsz1]; exact hIdx
    have hLim1 : Frame.SlotOk hi1 sLim := by unfold Frame.SlotOk; rw [hsz1]; exact hLim
    obtain ⟨st2, hpc2⟩ := ind_step_jult hwf hcode hjult hpc1 hexLt hsz hhi1 hIdx1 hLim1
    have hgI : getSlotD hi1 sIdx = getSlotD hi sIdx + 1 := getSlotD_set_same hIdx hhi
    have hgL : getSlotD hi1 sLim = getSlotD hi sLim := getSlotD_set_ne hIdx hhi hne.symm
    rw [hgI, hgL] at st2
    refine ⟨if getSlotD hi sIdx + 1 < getSlotD hi sLim then backPc.toUSize else pc + 1 + 1,
      st1.trans st2, ?_⟩
    split <;> simp [hpc2, Nat.add_assoc]

public theorem ext_dite_ok {p : Prop} [Decidable p] {α : Type} {ex : α}
    {hi mem hi' mem' : ByteArray} {t : p → KernelLinOut α}
    (h : (if hp : p then t hp else KernelLinOut.fallback hi mem) = .ok ex hi' mem') :
    ∃ hp : p, t hp = .ok ex hi' mem' := by
  by_cases hp : p <;> simp only [hp, ↓reduceDIte] at h
  · exact ⟨hp, h⟩
  · cases h

public theorem ext_ite_ok {p : Prop} [Decidable p] {α : Type} {ex : α}
    {hi mem hi' mem' : ByteArray} {t : KernelLinOut α}
    (h : (if p then t else KernelLinOut.fallback hi mem) = .ok ex hi' mem') :
    p ∧ t = .ok ex hi' mem' := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h
  · exact ⟨hp, h⟩
  · cases h

public theorem ext_beq_comm (a b : UInt64) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · have h2 : b ≠ a := Ne.symm h
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h2]

public theorem ext_indSetSz_get_eq {sz : Nat} {hlim : sz < USize.size} {hi : ByteArray}
    {hsz : hi.size = sz} {s d : Slot} {v : UInt64} {hd : d.toNat * 8 + 7 < sz} :
    getSlotD (indSetSz sz hlim hi hsz d v hd).1 s =
      if s == d then v else getSlotD hi s := by
  dsimp only [indSetSz]
  by_cases hsd : s = d
  · subst hsd; simp [getSlotD_set_same]
  · simp only [beq_eq_false_iff_ne.mpr hsd, Bool.false_eq_true, ↓reduceIte]
    exact getSlotD_set_ne _ _ hsd

private theorem ext_ld4_st4_disj {mem : ByteArray} {base a w v : UInt64}
    (hsz : mem.size < USize.size)
    (ha : indAddr4Ok mem.size.toUInt64 (indU32Addr base a) = true)
    (hw : indAddr4Ok mem.size.toUInt64 (indU32Addr base w) = true)
    (hne : indU32Addr base a ≠ indU32Addr base w)
    (ha' : (indU32Addr base a).toUSize.toNat + 3 <
      (st4 mem (indU32Addr base w).toUSize v (indAddr4Ok_lt hsz hw) hsz).size)
    (hsz' : (st4 mem (indU32Addr base w).toUSize v (indAddr4Ok_lt hsz hw) hsz).size < USize.size) :
    ld4 (st4 mem (indU32Addr base w).toUSize v (indAddr4Ok_lt hsz hw) hsz)
      (indU32Addr base a).toUSize ha' hsz' =
    ld4 mem (indU32Addr base a).toUSize (indAddr4Ok_lt hsz ha) hsz := by
  have hsh : ∀ x : UInt64, (x <<< 2).toNat % 4 = 0 := fun x => by
    rw [UInt64.toNat_shiftLeft]; change (x.toNat <<< (2 % 64)) % 2 ^ 64 % 4 = 0
    have h4 : 2 ^ 64 = 4 * 2 ^ 62 := by decide
    rw [Nat.shiftLeft_eq, show 2 % 64 = 2 from rfl, h4, Nat.mod_mul_right_mod]; omega
  have hmod : ∀ x : UInt64, (indU32Addr base x).toNat % 4 = base.toNat % 4 := fun x => by
    unfold indU32Addr; rw [UInt64.toNat_add]
    have h4 : 2 ^ 64 = 4 * 2 ^ 62 := by decide
    have := hsh x; rw [h4, Nat.mod_mul_right_mod]; omega
  have hszN := ind_memSize_toUInt64_toNat hsz
  have htoN : ∀ x, indAddr4Ok mem.size.toUInt64 x = true → x.toUSize.toNat = x.toNat := by
    intro x hx; unfold indAddr4Ok at hx; simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    have hle : x.toNat ≤ mem.size := by have : x.toNat ≤ mem.size.toUInt64.toNat := hx.1; omega
    have hltU : x.toNat < USize.size := by omega
    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hltU]
  have haN := htoN _ ha; have hwN := htoN _ hw
  have hneN : (indU32Addr base a).toNat ≠ (indU32Addr base w).toNat :=
    fun h => hne (UInt64.toNat.inj h)
  have hmA := hmod a; have hmW := hmod w
  have hdisj : (indU32Addr base w).toUSize.toNat + 4 ≤ (indU32Addr base a).toUSize.toNat ∨
      (indU32Addr base a).toUSize.toNat + 4 ≤ (indU32Addr base w).toUSize.toNat := by omega
  unfold ld4 st4
  rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes]
  have hbyte : ∀ k (hk : k < 4)
      (h' : (indU32Addr base a).toUSize.toNat + k <
        (mem.usetUInt32LE (indU32Addr base w).toUSize v.toUInt32 (by
          have := indAddr4Ok_lt hsz hw; omega)).size),
      (mem.usetUInt32LE (indU32Addr base w).toUSize v.toUInt32 (by
          have := indAddr4Ok_lt hsz hw; omega))[(indU32Addr base a).toUSize.toNat + k]'h' =
        mem[(indU32Addr base a).toUSize.toNat + k]'(by have := indAddr4Ok_lt hsz ha; omega) := by
    intro k hk h'; rw [ByteArray.getElem_usetUInt32LE]; split; omega; rfl
  have h0 : ∀ (h' : (indU32Addr base a).toUSize.toNat <
        (mem.usetUInt32LE (indU32Addr base w).toUSize v.toUInt32 (by
          have := indAddr4Ok_lt hsz hw; omega)).size),
      (mem.usetUInt32LE (indU32Addr base w).toUSize v.toUInt32 (by
          have := indAddr4Ok_lt hsz hw; omega))[(indU32Addr base a).toUSize.toNat]'h' =
        mem[(indU32Addr base a).toUSize.toNat]'(by have := indAddr4Ok_lt hsz ha; omega) := by
    intro h'; rw [ByteArray.getElem_usetUInt32LE]; split; omega; rfl
  rw [h0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega)]

/-! ## 2. Soundness of `u32Chase` -/

public theorem checkIndU32ChaseAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32ChaseDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndU32ChaseAt fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndU32ChaseHi d hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  obtain ⟨ja, jb, exitPc, backPc, hHdr, hst3, hexLt, hEx, hBack, hLSz, hJeq, hLd, hEq, hMov, hJmp,
    hBnd, hDisj⟩ := checkIndU32ChaseAt_spec hchk
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    indSlotsAllDistinct, indSlotNotIn, bne_iff_ne] at hBnd hDisj
  rcases hBnd with ⟨hBLt, hXLt, hPLt⟩
  rcases hDisj with ⟨⟨hXB, hPB⟩, hPX⟩
  unfold execIndU32ChaseHi at hexec; dsimp only at hexec
  obtain ⟨_, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsB, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsX, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsP, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hneMax, hexec⟩ := ext_ite_ok hexec
  simp only [KernelLinOut.ok.injEq] at hexec
  rcases hexec with ⟨rfl, rfl, rfl⟩
  let base := Frame.get hi d.sBase hsB hhi
  have hloop : ∀ (fuel : UInt32) (pcC : USize) (hiC : ByteArray)
      (hhiC : hiC.size = hi.size) (hpcC : pcC.toNat = fn.entry.toNat + st)
      (hBC : getSlotD hiC d.sBase = base)
      (hroot : indU32ChaseLoop base mem.size.toUInt64 mem hsz rfl (getSlotD hiC d.sX) fuel ≠
        0xffffffffffffffff),
      let r := indU32ChaseLoop base mem.size.toUInt64 mem hsz rfl (getSlotD hiC d.sX) fuel
      ∃ pcEnd hiEnd,
        pcEnd.toNat = fn.entry.toNat + d.exitOff ∧
        LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧
        hiEnd.size = hi.size ∧
        getSlotD hiEnd d.sX = r ∧ getSlotD hiEnd d.sP = r ∧
        (∀ s, s ≠ d.sX → s ≠ d.sP → getSlotD hiEnd s = getSlotD hiC s) := by
    intro fuel
    induction hfn' : fuel.toNat using Nat.strongRecOn generalizing fuel with
    | ind k ih =>
      intro pcC hiC hhiC hpcC hBC hroot
      have hhiM : hiC.size < USize.size := hhiC ▸ hhi
      have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := hhiC ▸ hns
      let xC := getSlotD hiC d.sX
      have hUnf := hroot; unfold indU32ChaseLoop at hUnf; dsimp only at hUnf
      by_cases h4 : indAddr4Ok mem.size.toUInt64 (indU32Addr base (getSlotD hiC d.sX)) = true
      · simp only [h4, ↓reduceDIte] at hUnf
        let pC := ld4 mem (indU32Addr base xC).toUSize (indAddr4Ok_lt hsz h4) hsz
        obtain ⟨st0, hpc1⟩ := ind_step_ld4x hwf hcode hLd hpcC (by omega) hsz hhiM
          (slotOk_of_lt hnsC hPLt) (slotOk_of_lt hnsC hBLt) (slotOk_of_lt hnsC hXLt)
          (by rw [hBC]; exact indAddr4Ok_lt hsz h4)
        let hi1 := Frame.set hiC d.sP pC (slotOk_of_lt hnsC hPLt) hhiM
        have hst0' : LocalSteps P pcC hiC mem (pcC + 1) hi1 mem := by
          have hldEq : ld4 mem (indU32Addr (getSlotD hiC d.sBase) (getSlotD hiC d.sX)).toUSize
              (by rw [hBC]; exact indAddr4Ok_lt hsz h4) hsz = pC :=
            ld4_off_congr (by rw [hBC]) _ _
          rwa [hldEq] at st0
        have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hhiC
        obtain ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
        have hgP1 : getSlotD hi1 d.sP = pC := getSlotD_set_same ..
        have hgX1 : getSlotD hi1 d.sX = xC := getSlotD_set_ne _ _ hPX.symm
        have hjaOk : Frame.SlotOk hi1 ja := by
          rcases hJeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            first | exact slotOk_of_lt hns1 hPLt | exact slotOk_of_lt hns1 hXLt
        have hjbOk : Frame.SlotOk hi1 jb := by
          rcases hJeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            first | exact slotOk_of_lt hns1 hXLt | exact slotOk_of_lt hns1 hPLt
        obtain ⟨st1, hpc2⟩ := ind_step_jeq hwf hcode hEq hpc1 (by omega) hsz hhi1 hjaOk hjbOk
        have hcmpEq : (getSlotD hi1 ja == getSlotD hi1 jb) = (pC == xC) := by
          rcases hJeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hgP1, hgX1]
          · rw [hgP1, hgX1, ext_beq_comm]
        rw [hcmpEq] at st1
        by_cases hpx : (pC == xC) = true
        · have hpEqX : pC = xC := beq_iff_eq.mp hpx
          rw [ite_eq_left hpx] at st1
          have hrEq : indU32ChaseLoop base mem.size.toUInt64 mem hsz rfl (getSlotD hiC d.sX) fuel =
              pC := by
            conv => lhs; rw [indU32ChaseLoop]
            dsimp only; rw [dite_eq_left h4]; exact ite_eq_left hpx
          refine ⟨exitPc.toUSize, hi1, by rw [UInt32.toNat_toUSize, hEx],
            hst0'.trans st1, hsz1, ?_, ?_, ?_⟩
          · rw [hrEq, hgX1, hpEqX]
          · rw [hrEq, hgP1]
          · intro s _ h2; exact getSlotD_set_ne _ _ h2
        · have hpxF : (pC == xC) = false := Bool.eq_false_iff.mpr hpx
          rw [ite_eq_right hpx] at st1
          dsimp only [pC, xC] at hpxF
          simp only [hpxF, Bool.false_eq_true, ↓reduceIte] at hUnf
          by_cases hf0 : (fuel == 0) = true
          · simp only [hf0] at hUnf; exact absurd rfl hUnf
          · simp only [hf0] at hUnf
            have hne0 : fuel ≠ 0 := fun h => hf0 (by simp [h])
            have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero fun hz => hne0 (UInt32.toNat.inj hz)
            have hle1 : (1 : UInt32) ≤ fuel :=
              UInt32.le_iff_toNat_le.mpr (by change 1 ≤ fuel.toNat; omega)
            have hfm : (fuel - 1).toNat = fuel.toNat - 1 := by
              rw [UInt32.toNat_sub_of_le _ _ hle1]; rfl
            obtain ⟨st2, hpc3⟩ := ind_step_mov hwf hcode hMov hpc2 (by omega) hsz hhi1
              (slotOk_of_lt hns1 hXLt) (slotOk_of_lt hns1 hPLt)
            let hi2 := Frame.set hi1 d.sX pC (slotOk_of_lt hns1 hXLt) hhi1
            rw [hgP1] at st2
            have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
            obtain ⟨hhi2, _⟩ := indMeta hsz2 hhi hns
            have st3 := ind_step_jmp hcode hJmp hpc3 hsz hhi2
            have hpcB : backPc.toUSize.toNat = fn.entry.toNat + st := by
              rw [UInt32.toNat_toUSize, hBack]
            have hgX2 : getSlotD hi2 d.sX = pC := getSlotD_set_same ..
            have hgB2 : getSlotD hi2 d.sBase = base := by
              dsimp only [hi2]; rw [getSlotD_set_ne _ _ hXB.symm]
              dsimp only [hi1]; rw [getSlotD_set_ne _ _ hPB.symm, hBC]
            obtain ⟨pcEnd, hiEnd, hpcE, stR, hszE, hgXE, hgPE, hgOE⟩ :=
              ih (fuel - 1).toNat (by omega) (fuel - 1) rfl backPc.toUSize hi2 hsz2 hpcB hgB2
                (by rw [hgX2]; exact hUnf)
            have hrEq : indU32ChaseLoop base mem.size.toUInt64 mem hsz rfl
                  (getSlotD hiC d.sX) fuel =
                indU32ChaseLoop base mem.size.toUInt64 mem hsz rfl
                  (getSlotD hi2 d.sX) (fuel - 1) := by
              conv => lhs; rw [indU32ChaseLoop]
              dsimp only; rw [dite_eq_left h4, ite_eq_right hpx, dite_eq_right hf0, hgX2]
            refine ⟨pcEnd, hiEnd, hpcE, ((hst0'.trans st1).trans (st2.trans st3)).trans stR,
              hszE, by rw [hrEq]; exact hgXE, by rw [hrEq]; exact hgPE, ?_⟩
            intro s h1 h2
            rw [hgOE s h1 h2]; dsimp only [hi2]; rw [getSlotD_set_ne _ _ h1]
            dsimp only [hi1]; rw [getSlotD_set_ne _ _ h2]
      · simp only [h4] at hUnf; exact absurd rfl hUnf
  have hgB0 : getSlotD hi d.sBase = base := getSlotD_eq hsB hhi
  have hgX0 : getSlotD hi d.sX = Frame.get hi d.sX hsX hhi := getSlotD_eq hsX hhi
  obtain ⟨pcEnd, hiEnd, hpcE, stAll, hszE, hgXE, hgPE, hgOE⟩ :=
    hloop indChaseFuel pc hi rfl (by rwa [← hHdr]) hgB0
      (by rw [hgX0]; exact bne_iff_ne.mp hneMax)
  rw [hgX0] at hgXE hgPE
  refine ⟨pcEnd, hiEnd, hpcE, stAll, ?_⟩
  let r := indU32ChaseLoop base mem.size.toUInt64 mem hsz rfl
    (Frame.get hi d.sX hsX hhi) indChaseFuel
  have hhi'Sz : (indSetSz hi.size hhi (indSetSz hi.size hhi hi rfl d.sX r hsX).1
      (indSetSz hi.size hhi hi rfl d.sX r hsX).2 d.sP r hsP).1.size = hi.size := (indSetSz ..).2
  obtain ⟨hhiE, hnsE⟩ := indMeta hszE hhi hns
  obtain ⟨hhi', hns'⟩ := indMeta hhi'Sz hhi hns
  refine ind_frameLiveAgree_of_getSlotD hLSz hnsE hhiE hns' hhi' ?_
  intro s _ _
  rw [ext_indSetSz_get_eq, ext_indSetSz_get_eq]
  by_cases hP : s = d.sP
  · subst hP; simp [hgPE, base]
  · by_cases hX : s = d.sX
    · subst hX; simp [beq_eq_false_iff_ne.mpr hPX.symm, hgXE, base]
    · simp only [beq_eq_false_iff_ne.mpr hP, beq_eq_false_iff_ne.mpr hX, Bool.false_eq_true,
        ↓reduceIte]
      exact hgOE s hX hP

/-! ## 3. Soundness of `u32PathCompress` (Form 1) -/

private theorem indU32PathCompSafe_ld4_val {base root x p : UInt64} {rem : Nat} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hsafe : indU32PathCompSafe base root x p rem mem)
    (hxOk : indAddr4Ok mem.size.toUInt64 (indU32Addr base x) = true)
    (hpOk : indAddr4Ok mem.size.toUInt64 (indU32Addr base p) = true) :
    let mem1 := st4 mem (indU32Addr base x).toUSize root (indAddr4Ok_lt hsz hxOk) hsz
    let hsz1 : mem1.size = mem.size := by unfold mem1 st4; exact ByteArray.size_usetUInt32LE ..
    let nxt := ld4 mem1 (indU32Addr base p).toUSize (indAddr4Ok_lt (hsz1 ▸ hsz) (hsz1 ▸ hpOk))
      (hsz1 ▸ hsz)
    (rem = 1 → nxt = root) ∧ (1 < rem → nxt ≠ root) := by
  rcases hsafe with ⟨mem0, hsz0, aX0, hszEq, _, horb, hneX, hldEq⟩
  have hpOk0 : indAddr4Ok mem0.size.toUInt64 (indU32Addr base p) = true := hszEq ▸ hpOk
  have hld0 := hldEq 0 horb.1 (indAddr4Ok_lt hsz hpOk) hsz (indAddr4Ok_lt hsz0 hpOk0)
  dsimp only [indIter] at hld0
  have hnxtEq : ld4 (st4 mem (indU32Addr base x).toUSize root (indAddr4Ok_lt hsz hxOk) hsz)
      (indU32Addr base p).toUSize
      (indAddr4Ok_lt (by unfold st4; rw [ByteArray.size_usetUInt32LE]; exact hsz)
        (by unfold st4; rw [ByteArray.size_usetUInt32LE]; exact hpOk))
      (by unfold st4; rw [ByteArray.size_usetUInt32LE]; exact hsz) =
      indU32OrbitStep base mem0 hsz0 p := by
    rw [ext_ld4_st4_disj hsz hpOk hxOk (hneX 0 horb.1), hld0]
    unfold indU32OrbitStep; simp only [hpOk0, ↓reduceDIte]
  refine ⟨fun hr1 => ?_, fun hgt => ?_⟩
  · change _ = root; rw [hnxtEq]; have h2 := horb.2.2.2; subst hr1; simpa [indIter] using h2
  · change _ ≠ root; rw [hnxtEq]; exact horb.2.2.1 0 (by omega)

public theorem checkIndU32PathCompressAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32PathCompressDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndU32PathCompressAt fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndU32PathCompressHi d hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  obtain ⟨ja, jb, exitPc, backPc, hHdr, hst5, hexLt, hEx, hBack, hLSz, hJeq, hSt, hLd, hEq, hM1,
    hM2, hJmp, hBnd, hDisj⟩ := checkIndU32PathCompressAt_spec hchk
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    indSlotsAllDistinct, indSlotNotIn, bne_iff_ne] at hBnd hDisj
  rcases hBnd with ⟨hBLt, hRLt, hXLt, hPLt, hNLt⟩
  rcases hDisj with ⟨⟨hRB, hXB, hPB, hNB⟩, ⟨hXR, hPR, hNR⟩, ⟨hPX, hNX⟩, hNP⟩
  unfold execIndU32PathCompressHi at hexec; dsimp only at hexec
  obtain ⟨_, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsB, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsR, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsX, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsP, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsN, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hx0, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hp0, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hne0, hexec⟩ := ext_dite_ok hexec
  let base := Frame.get hi d.sBase hsB hhi
  let root := Frame.get hi d.sRoot hsR hhi
  let x0 := Frame.get hi d.sX hsX hhi
  let p0 := Frame.get hi d.sP hsP hhi
  have hgB0 : getSlotD hi d.sBase = base := getSlotD_eq hsB hhi
  have hgR0 : getSlotD hi d.sRoot = root := getSlotD_eq hsR hhi
  have hgX0 : getSlotD hi d.sX = x0 := getSlotD_eq hsX hhi
  have hgP0 : getSlotD hi d.sP = p0 := getSlotD_eq hsP hhi
  by_cases h1 : (ld4 mem (indU32Addr base p0).toUSize (indAddr4Ok_lt hsz hp0) hsz == root) = true
  · dsimp only [base, root, p0] at h1
    simp only [h1, ↓reduceIte, KernelLinOut.ok.injEq] at hexec
    rcases hexec with ⟨rfl, rfl, rfl⟩
    have hnxtEq : ld4 mem (indU32Addr base p0).toUSize (indAddr4Ok_lt hsz hp0) hsz = root :=
      beq_iff_eq.mp h1
    obtain ⟨st0, hpc1⟩ := ext_step_st4x hwf hcode hSt (by rwa [← hHdr]) (by omega) hsz hhi
      (slotOk_of_lt hns hRLt) (slotOk_of_lt hns hBLt) (slotOk_of_lt hns hXLt)
      (by rw [hgB0, hgX0]; exact indAddr4Ok_lt hsz hx0)
    let mem1 := st4 mem (indU32Addr base x0).toUSize root (indAddr4Ok_lt hsz hx0) hsz
    have hmem1Eq : st4 mem (indU32Addr (getSlotD hi d.sBase) (getSlotD hi d.sX)).toUSize
        (getSlotD hi d.sRoot) (by rw [hgB0, hgX0]; exact indAddr4Ok_lt hsz hx0) hsz = mem1 := by
      rw [hgR0]; exact st4_off_congr (by rw [hgB0, hgX0]) _ _
    rw [hmem1Eq] at st0
    have hszM1 : mem1.size = mem.size := by unfold mem1 st4; exact ByteArray.size_usetUInt32LE ..
    obtain ⟨st1, hpc2⟩ := ind_step_ld4x hwf hcode hLd hpc1 (by omega) (hszM1 ▸ hsz) hhi
      (slotOk_of_lt hns hNLt) (slotOk_of_lt hns hBLt) (slotOk_of_lt hns hPLt)
      (by rw [hgB0, hgP0, hszM1]; exact indAddr4Ok_lt hsz hp0)
    have hld1Eq : ld4 mem1 (indU32Addr (getSlotD hi d.sBase) (getSlotD hi d.sP)).toUSize
        (by rw [hgB0, hgP0, hszM1]; exact indAddr4Ok_lt hsz hp0) (hszM1 ▸ hsz) = root := by
      have hcongr := ld4_off_congr (mem := mem1) (hsz := hszM1 ▸ hsz)
        (show (indU32Addr (getSlotD hi d.sBase) (getSlotD hi d.sP)).toUSize =
          (indU32Addr base p0).toUSize by rw [hgB0, hgP0])
        (by rw [hgB0, hgP0, hszM1]; exact indAddr4Ok_lt hsz hp0)
        (by rw [hszM1]; exact indAddr4Ok_lt hsz hp0)
      rw [hcongr]
      exact (ext_ld4_st4_disj hsz hp0 hx0 (bne_iff_ne.mp hne0) _ _).trans hnxtEq
    rw [hld1Eq] at st1
    let hi1 := Frame.set hi d.sNext root (slotOk_of_lt hns hNLt) hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size ..
    obtain ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
    have hjaOk : Frame.SlotOk hi1 ja := by
      rcases hJeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact slotOk_of_lt hns1 hNLt | exact slotOk_of_lt hns1 hRLt
    have hjbOk : Frame.SlotOk hi1 jb := by
      rcases hJeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact slotOk_of_lt hns1 hRLt | exact slotOk_of_lt hns1 hNLt
    obtain ⟨st2, _⟩ := ind_step_jeq hwf hcode hEq hpc2 (by omega) (hszM1 ▸ hsz) hhi1 hjaOk hjbOk
    have hcmp1 : (getSlotD hi1 ja == getSlotD hi1 jb) = true := by
      have hN1 : getSlotD hi1 d.sNext = root := getSlotD_set_same ..
      have hR1 : getSlotD hi1 d.sRoot = root := by
        dsimp only [hi1]; rw [getSlotD_set_ne _ _ hNR.symm, hgR0]
      rcases hJeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hN1, hR1]
    rw [ite_eq_left hcmp1] at st2
    refine ⟨exitPc.toUSize, hi1, by rw [UInt32.toNat_toUSize, hEx], (st0.trans st1).trans st2, ?_⟩
    have hhi'Sz : (indSetSz hi.size hhi hi rfl d.sNext root hsN).1.size = hi.size := (indSetSz ..).2
    obtain ⟨hhi', hns'⟩ := indMeta hhi'Sz hhi hns
    refine ind_frameLiveAgree_of_getSlotD hLSz hns1 hhi1 hns' hhi' ?_
    intro s _ _; rw [ext_indSetSz_get_eq]
    by_cases hN : s = d.sNext
    · subst hN; simp only [beq_self_eq_true, ↓reduceIte]; exact getSlotD_set_same ..
    · simp only [beq_eq_false_iff_ne.mpr hN, Bool.false_eq_true, ↓reduceIte]
      exact getSlotD_set_ne _ _ hN
  · dsimp only [base, root, p0] at h1
    rw [ite_eq_right h1] at hexec
    obtain ⟨hst, hexec⟩ := ext_dite_ok hexec
    simp only [KernelLinOut.ok.injEq] at hexec
    rcases hexec with ⟨rfl, rfl, rfl⟩
    have hloop : ∀ (rem : Nat) (pcC : USize) (hiC memC : ByteArray)
        (hszC : memC.size = mem.size) (hhiC : hiC.size = hi.size)
        (hpcC : pcC.toNat = fn.entry.toNat + st)
        (hBC : getSlotD hiC d.sBase = base) (hRC : getSlotD hiC d.sRoot = root)
        (hsafeC : indU32PathCompSafe base root (getSlotD hiC d.sX) (getSlotD hiC d.sP) rem memC),
        let res := indU32PathCompExec base root (getSlotD hiC d.sX) (getSlotD hiC d.sP) rem memC
          (hszC ▸ hsz) hsafeC
        ∃ pcEnd hiEnd,
          pcEnd.toNat = fn.entry.toNat + d.exitOff ∧
          LocalSteps P pcC hiC memC pcEnd hiEnd res.2.2 ∧
          hiEnd.size = hi.size ∧
          getSlotD hiEnd d.sX = res.1 ∧ getSlotD hiEnd d.sP = res.2.1 ∧
          getSlotD hiEnd d.sNext = root ∧
          (∀ s, s ≠ d.sX → s ≠ d.sP → s ≠ d.sNext → getSlotD hiEnd s = getSlotD hiC s) := by
      intro rem
      induction rem using Nat.strongRecOn with
      | ind rem ih =>
        intro pcC hiC memC hszC hhiC hpcC hBC hRC hsafeC
        have hszM : memC.size < USize.size := hszC ▸ hsz
        have hhiM : hiC.size < USize.size := hhiC ▸ hhi
        have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := hhiC ▸ hns
        let xC := getSlotD hiC d.sX; let pC := getSlotD hiC d.sP
        have hok := indU32PathCompSafe_head hsafeC
        have hpos : 0 < rem := by
          rcases hsafeC with ⟨_, _, _, _, _, horb, _, _⟩; exact horb.1
        obtain ⟨st0, hpc1⟩ := ext_step_st4x hwf hcode hSt hpcC (by omega) hszM hhiM
          (slotOk_of_lt hnsC hRLt) (slotOk_of_lt hnsC hBLt) (slotOk_of_lt hnsC hXLt)
          (by rw [hBC]; exact indAddr4Ok_lt hszM hok.1)
        let mem1 := st4 memC (indU32Addr base xC).toUSize root (indAddr4Ok_lt hszM hok.1) hszM
        have hmem1Eq : st4 memC (indU32Addr (getSlotD hiC d.sBase) (getSlotD hiC d.sX)).toUSize
            (getSlotD hiC d.sRoot) (by rw [hBC]; exact indAddr4Ok_lt hszM hok.1) hszM = mem1 := by
          rw [hRC]; exact st4_off_congr (by rw [hBC]) _ _
        rw [hmem1Eq] at st0
        have hszM1 : mem1.size = memC.size := by
          unfold mem1 st4; exact ByteArray.size_usetUInt32LE ..
        obtain ⟨st1, hpc2⟩ := ind_step_ld4x hwf hcode hLd hpc1 (by omega) (hszM1 ▸ hszM) hhiM
          (slotOk_of_lt hnsC hNLt) (slotOk_of_lt hnsC hBLt) (slotOk_of_lt hnsC hPLt)
          (by rw [hBC, hszM1]; exact indAddr4Ok_lt hszM hok.2)
        let nxt := ld4 mem1 (indU32Addr base pC).toUSize
          (indAddr4Ok_lt (hszM1 ▸ hszM) (hszM1 ▸ hok.2)) (hszM1 ▸ hszM)
        have hld1Eq : ld4 mem1 (indU32Addr (getSlotD hiC d.sBase) (getSlotD hiC d.sP)).toUSize
            (by rw [hBC, hszM1]; exact indAddr4Ok_lt hszM hok.2) (hszM1 ▸ hszM) = nxt :=
          ld4_off_congr (by rw [hBC]) _ _
        rw [hld1Eq] at st1
        let hi1 := Frame.set hiC d.sNext nxt (slotOk_of_lt hnsC hNLt) hhiM
        have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hhiC
        obtain ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
        have hjaOk : Frame.SlotOk hi1 ja := by
          rcases hJeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            first | exact slotOk_of_lt hns1 hNLt | exact slotOk_of_lt hns1 hRLt
        have hjbOk : Frame.SlotOk hi1 jb := by
          rcases hJeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            first | exact slotOk_of_lt hns1 hRLt | exact slotOk_of_lt hns1 hNLt
        obtain ⟨st2, hpc3⟩ := ind_step_jeq hwf hcode hEq hpc2 (by omega) (hszM1 ▸ hszM) hhi1
          hjaOk hjbOk
        have hN1 : getSlotD hi1 d.sNext = nxt := getSlotD_set_same ..
        have hR1 : getSlotD hi1 d.sRoot = root := by
          dsimp only [hi1]; rw [getSlotD_set_ne _ _ hNR.symm, hRC]
        have hcmpEq : (getSlotD hi1 ja == getSlotD hi1 jb) = (nxt == root) := by
          rcases hJeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hN1, hR1]
          · rw [hN1, hR1, ext_beq_comm]
        rw [hcmpEq] at st2
        have hval := indU32PathCompSafe_ld4_val hszM hsafeC hok.1 hok.2
        by_cases hgt : 1 < rem
        · have hneR : nxt ≠ root := hval.2 hgt
          have hbf : (nxt == root) = false := beq_eq_false_iff_ne.mpr hneR
          rw [ite_eq_right (by simp [hbf])] at st2
          obtain ⟨st3, hpc4⟩ := ind_step_mov hwf hcode hM1 hpc3 (by omega) (hszM1 ▸ hszM) hhi1
            (slotOk_of_lt hns1 hXLt) (slotOk_of_lt hns1 hPLt)
          let hi2 := Frame.set hi1 d.sX pC (slotOk_of_lt hns1 hXLt) hhi1
          have hgP1 : getSlotD hi1 d.sP = pC := getSlotD_set_ne _ _ hNP.symm
          rw [hgP1] at st3
          have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
          obtain ⟨hhi2, hns2⟩ := indMeta hsz2 hhi hns
          obtain ⟨st4, hpc5⟩ := ind_step_mov hwf hcode hM2 hpc4 (by omega) (hszM1 ▸ hszM) hhi2
            (slotOk_of_lt hns2 hPLt) (slotOk_of_lt hns2 hNLt)
          let hi3 := Frame.set hi2 d.sP nxt (slotOk_of_lt hns2 hPLt) hhi2
          have hgN2 : getSlotD hi2 d.sNext = nxt := by
            dsimp only [hi2]; rw [getSlotD_set_ne _ _ hNX, hN1]
          rw [hgN2] at st4
          have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
          obtain ⟨hhi3, _⟩ := indMeta hsz3 hhi hns
          have st5 := ind_step_jmp hcode hJmp hpc5 (hszM1 ▸ hszM) hhi3
          have hgX3 : getSlotD hi3 d.sX = pC := by
            dsimp only [hi3]; rw [getSlotD_set_ne _ _ hPX.symm]
            dsimp only [hi2]; rw [getSlotD_set_same]
          have hgP3 : getSlotD hi3 d.sP = nxt := getSlotD_set_same ..
          have hO3 : ∀ s, s ≠ d.sX → s ≠ d.sP → s ≠ d.sNext → getSlotD hi3 s = getSlotD hiC s := by
            intro s h1 h2 h3
            dsimp only [hi3]; rw [getSlotD_set_ne _ _ h2]
            dsimp only [hi2]; rw [getSlotD_set_ne _ _ h1]
            dsimp only [hi1]; rw [getSlotD_set_ne _ _ h3]
          have hsafe1 := indU32PathCompSafe_step hszM hgt hsafeC hok.1 hok.2
          obtain ⟨pcEnd, hiEnd, hpcE, stR, hszE, hgXE, hgPE, hgNE, hgOE⟩ :=
            ih (rem - 1) (by omega) backPc.toUSize hi3 mem1 (hszM1.trans hszC) hsz3
              (by rw [UInt32.toNat_toUSize, hBack])
              (by rw [hO3 d.sBase hXB.symm hPB.symm hNB.symm]; exact hBC)
              (by rw [hO3 d.sRoot hXR.symm hPR.symm hNR.symm]; exact hRC)
              (by rw [hgX3, hgP3]; exact hsafe1)
          have hexecUnf : indU32PathCompExec base root xC pC rem memC hszM hsafeC =
              indU32PathCompExec base root (getSlotD hi3 d.sX) (getSlotD hi3 d.sP) (rem - 1) mem1
                ((hszM1.trans hszC) ▸ hsz) (by rw [hgX3, hgP3]; exact hsafe1) := by
            conv => lhs; rw [indU32PathCompExec]
            simp only [hgt, ↓reduceDIte, hgX3, hgP3, mem1, nxt]
          refine ⟨pcEnd, hiEnd, hpcE, ?_, hszE, ?_, ?_, hgNE, ?_⟩
          · rw [hexecUnf]
            exact (((st0.trans st1).trans st2).trans ((st3.trans st4).trans st5)).trans stR
          · rw [hexecUnf]; exact hgXE
          · rw [hexecUnf]; exact hgPE
          · intro s h1 h2 h3; rw [hgOE s h1 h2 h3, hO3 s h1 h2 h3]
        · have hr1 : rem = 1 := by omega
          have hnxtR : nxt = root := hval.1 hr1
          have hbt : (nxt == root) = true := beq_iff_eq.mpr hnxtR
          rw [ite_eq_left hbt] at st2
          have hexecUnf : indU32PathCompExec base root xC pC rem memC hszM hsafeC =
              (xC, pC, mem1) := by
            conv => lhs; rw [indU32PathCompExec]
            simp only [hgt, ↓reduceDIte, mem1]
          refine ⟨exitPc.toUSize, hi1, by rw [UInt32.toNat_toUSize, hEx], ?_, hsz1, ?_, ?_, ?_, ?_⟩
          · rw [hexecUnf]; exact (st0.trans st1).trans st2
          · rw [hexecUnf]; dsimp only [hi1]; exact getSlotD_set_ne _ _ hNX.symm
          · rw [hexecUnf]; dsimp only [hi1]; exact getSlotD_set_ne _ _ hNP.symm
          · rw [hN1, hnxtR]
          · intro s _ _ h3; exact getSlotD_set_ne _ _ h3
    have hres : indU32PathCompCheck base root (indU32Addr base x0) mem.size.toUInt64 mem hsz rfl
        p0 1 indChaseFuel ≠ 0 := bne_iff_ne.mp hst
    have horb := (indU32PathCompCheck_orbit (hacc := by decide) (haccPos := by decide) rfl hres).2
    let rem0 := (indU32PathCompCheck base root (indU32Addr base x0) mem.size.toUInt64 mem hsz rfl
      p0 1 indChaseFuel).toNat - 1 + 1
    obtain ⟨pcEnd, hiEnd, hpcE, stAll, hszE, hgXE, hgPE, hgNE, hgOE⟩ :=
      hloop rem0 pc hi mem rfl rfl (by rwa [← hHdr]) hgB0 hgR0
        (by rw [hgX0, hgP0]; exact indU32PathCompSafe_init hx0 horb)
    have hresEq : indU32PathCompExec base root (getSlotD hi d.sX) (getSlotD hi d.sP) rem0 mem hsz
        (by rw [hgX0, hgP0]; exact indU32PathCompSafe_init hx0 horb) =
        indU32PathCompExec base root x0 p0 rem0 mem hsz (indU32PathCompSafe_init hx0 horb) := by
      simp only [hgX0, hgP0]
    rw [hresEq] at stAll hgXE hgPE
    refine ⟨pcEnd, hiEnd, hpcE, stAll, ?_⟩
    let res := indU32PathCompExec base root x0 p0 rem0 mem hsz (indU32PathCompSafe_init hx0 horb)
    have hhi'Sz : (indSetSz hi.size hhi (indSetSz hi.size hhi
        (indSetSz hi.size hhi hi rfl d.sX res.1 hsX).1
        (indSetSz hi.size hhi hi rfl d.sX res.1 hsX).2 d.sP res.2.1 hsP).1
        (indSetSz hi.size hhi (indSetSz hi.size hhi hi rfl d.sX res.1 hsX).1
        (indSetSz hi.size hhi hi rfl d.sX res.1 hsX).2 d.sP res.2.1 hsP).2
        d.sNext root hsN).1.size = hi.size := (indSetSz ..).2
    obtain ⟨hhiE, hnsE⟩ := indMeta hszE hhi hns
    obtain ⟨hhi', hns'⟩ := indMeta hhi'Sz hhi hns
    refine ind_frameLiveAgree_of_getSlotD hLSz hnsE hhiE hns' hhi' ?_
    intro s _ _
    rw [ext_indSetSz_get_eq, ext_indSetSz_get_eq, ext_indSetSz_get_eq]
    by_cases hN : s = d.sNext
    · subst hN; simp [hgNE, root]
    · by_cases hP : s = d.sP
      · subst hP; simp [beq_eq_false_iff_ne.mpr hNP.symm, hgPE, rem0, base, root, x0, p0]
      · by_cases hX : s = d.sX
        · subst hX
          simp [beq_eq_false_iff_ne.mpr hNX.symm, beq_eq_false_iff_ne.mpr hPX.symm,
            hgXE, rem0, base, root, x0, p0]
        · simp only [beq_eq_false_iff_ne.mpr hN, beq_eq_false_iff_ne.mpr hP,
            beq_eq_false_iff_ne.mpr hX, Bool.false_eq_true, ↓reduceIte]
          exact hgOE s hX hP hN

/-! ## 4. Soundness of `u32PathCompress2` (Form 2) -/

private theorem indU32PathComp2Safe_ld4_val {base root x : UInt64} {rem : Nat} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hsafe : indU32PathComp2Safe base root x rem mem)
    (hxOk : indAddr4Ok mem.size.toUInt64 (indU32Addr base x) = true) :
    let nxt := ld4 mem (indU32Addr base x).toUSize (indAddr4Ok_lt hsz hxOk) hsz
    (rem = 1 → nxt = root) ∧ (1 < rem → nxt ≠ root) := by
  rcases hsafe with ⟨mem0, hsz0, hszEq, horb, hldEq⟩
  have hxOk0 : indAddr4Ok mem0.size.toUInt64 (indU32Addr base x) = true := hszEq ▸ hxOk
  have hld0 := hldEq 0 horb.1 (indAddr4Ok_lt hsz hxOk) hsz (indAddr4Ok_lt hsz0 hxOk0)
  dsimp only [indIter] at hld0
  have hnxtEq : ld4 mem (indU32Addr base x).toUSize (indAddr4Ok_lt hsz hxOk) hsz =
      indU32OrbitStep base mem0 hsz0 x := by
    rw [hld0]; unfold indU32OrbitStep; simp only [hxOk0, ↓reduceDIte]
  refine ⟨fun hr1 => ?_, fun hgt => ?_⟩
  · change _ = root; rw [hnxtEq]; have h2 := horb.2.2.2; subst hr1; simpa [indIter] using h2
  · change _ ≠ root; rw [hnxtEq]; exact horb.2.2.1 0 (by omega)

public theorem checkIndU32PathCompress2At_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32PathCompress2Desc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndU32PathCompress2At fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndU32PathCompress2Hi d hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  obtain ⟨a1, b1, ja, jb, exitPc, backPc, hHdr, hst5, hexLt, hEx, hBack, hLSz, hCm, hJeq, hShl,
    hAdd, hLd, hEq, hSt, hJmp, hBnd, hDisj⟩ := checkIndU32PathCompress2At_spec hchk
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    indSlotsAllDistinct, indSlotNotIn, bne_iff_ne] at hBnd hDisj
  rcases hBnd with ⟨hBLt, hRLt, hXLt, hALt⟩
  rcases hDisj with ⟨⟨hRB, hXB, hAB⟩, ⟨hXR, hAR⟩, hAX⟩
  unfold execIndU32PathCompress2Hi at hexec; dsimp only at hexec
  obtain ⟨_, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsB, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsR, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsX, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsA, hexec⟩ := ext_dite_ok hexec
  obtain ⟨h0, hexec⟩ := ext_dite_ok hexec
  let base := Frame.get hi d.sBase hsB hhi
  let root := Frame.get hi d.sRoot hsR hhi
  let x0 := Frame.get hi d.sX hsX hhi
  have hgB0 : getSlotD hi d.sBase = base := getSlotD_eq hsB hhi
  have hgR0 : getSlotD hi d.sRoot = root := getSlotD_eq hsR hhi
  have hgX0 : getSlotD hi d.sX = x0 := getSlotD_eq hsX hhi
  have hStepHead : ∀ (pcC : USize) (hiC memC : ByteArray) (hszC : memC.size < USize.size)
      (hhiC : hiC.size = hi.size) (hpcC : pcC.toNat = fn.entry.toNat + st)
      (hBC : getSlotD hiC d.sBase = base) (hRC : getSlotD hiC d.sRoot = root)
      (hxOk : indAddr4Ok memC.size.toUInt64 (indU32Addr base (getSlotD hiC d.sX)) = true),
      let aX := indU32Addr base (getSlotD hiC d.sX)
      let nxt := ld4 memC aX.toUSize (indAddr4Ok_lt hszC hxOk) hszC
      ∃ hi3 pc3,
        LocalSteps P pcC hiC memC pc3 hi3 memC ∧
        (if nxt == root then pc3.toNat = fn.entry.toNat + d.exitOff
         else pc3.toNat = fn.entry.toNat + (st + 4)) ∧
        hi3.size = hi.size ∧
        getSlotD hi3 d.sAddr = aX ∧ getSlotD hi3 d.sX = nxt ∧
        (∀ s, s ≠ d.sAddr → s ≠ d.sX → getSlotD hi3 s = getSlotD hiC s) := by
    intro pcC hiC memC hszC hhiC hpcC hBC hRC hxOk
    have hhiM : hiC.size < USize.size := hhiC ▸ hhi
    have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := hhiC ▸ hns
    let xC := getSlotD hiC d.sX
    let aX := indU32Addr base xC
    obtain ⟨st0, hpc1⟩ := ind_step_shlI hwf hcode hShl hpcC (by omega) hszC hhiM
      (slotOk_of_lt hnsC hALt) (slotOk_of_lt hnsC hXLt)
    let hi1 := Frame.set hiC d.sAddr ((xC <<< (2 : UInt8).toUInt64) &&& 0xffffffffffffffff)
      (slotOk_of_lt hnsC hALt) hhiM
    have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hhiC
    have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
    have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := hsz1 ▸ hns
    have hgA1 : getSlotD hi1 d.sAddr = xC <<< 2 := by
      have h := getSlotD_set_same (hi := hiC) (d := d.sAddr)
        (v := (xC <<< (2 : UInt8).toUInt64) &&& 0xffffffffffffffff) (slotOk_of_lt hnsC hALt) hhiM
      change getSlotD (Frame.set hiC d.sAddr ((xC <<< (2 : UInt8).toUInt64) &&& 0xffffffffffffffff)
        (slotOk_of_lt hnsC hALt) hhiM) d.sAddr = xC <<< 2
      rw [h, ind_u64_and_allOnes]; rfl
    have hgB1 : getSlotD hi1 d.sBase = base := by
      have h := getSlotD_set_ne (hi := hiC) (d := d.sAddr) (s := d.sBase)
        (v := (xC <<< (2 : UInt8).toUInt64) &&& 0xffffffffffffffff)
        (slotOk_of_lt hnsC hALt) hhiM hAB.symm
      exact h.trans hBC
    have ha1Ok : Frame.SlotOk hi1 a1 := by
      rcases indCommArg?_spec hCm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
        first | exact slotOk_of_lt hns1 hALt | exact slotOk_of_lt hns1 hBLt
    have hb1Ok : Frame.SlotOk hi1 b1 := by
      rcases indCommArg?_spec hCm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
        first | exact slotOk_of_lt hns1 hBLt | exact slotOk_of_lt hns1 hALt
    obtain ⟨st1, hpc2⟩ := ind_step_addM hwf hcode hAdd hpc1 (by omega) hszC hhi1
      (slotOk_of_lt hns1 hALt) ha1Ok hb1Ok
    have hAddVal : getSlotD hi1 a1 + getSlotD hi1 b1 = aX := by
      unfold aX indU32Addr
      rcases indCommArg?_spec hCm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rw [hgA1, hgB1, UInt64.add_comm]
      · rw [hgA1, hgB1]
    rw [hAddVal] at st1
    let hi2 := Frame.set hi1 d.sAddr aX (slotOk_of_lt hns1 hALt) hhi1
    have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
    obtain ⟨hhi2, hns2⟩ := indMeta hsz2 hhi hns
    have hgA2 : getSlotD hi2 d.sAddr = aX := getSlotD_set_same ..
    obtain ⟨st2, hpc3⟩ := ind_step_ld4 hwf hcode hLd hpc2 (by omega) hszC hhi2
      (slotOk_of_lt hns2 hXLt) (slotOk_of_lt hns2 hALt)
      (by rw [hgA2]; exact indAddr4Ok_lt hszC hxOk)
    let nxt := ld4 memC aX.toUSize (indAddr4Ok_lt hszC hxOk) hszC
    have hldEq : ld4 memC (getSlotD hi2 d.sAddr).toUSize
        (by rw [hgA2]; exact indAddr4Ok_lt hszC hxOk) hszC = nxt :=
      ld4_off_congr (congrArg UInt64.toUSize hgA2) _ _
    rw [hldEq] at st2
    let hi3 := Frame.set hi2 d.sX nxt (slotOk_of_lt hns2 hXLt) hhi2
    have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
    obtain ⟨hhi3, hns3⟩ := indMeta hsz3 hhi hns
    have hjaOk : Frame.SlotOk hi3 ja := by
      rcases hJeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact slotOk_of_lt hns3 hXLt | exact slotOk_of_lt hns3 hRLt
    have hjbOk : Frame.SlotOk hi3 jb := by
      rcases hJeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact slotOk_of_lt hns3 hRLt | exact slotOk_of_lt hns3 hXLt
    obtain ⟨st3, hpc4⟩ := ind_step_jeq hwf hcode hEq hpc3 (by omega) hszC hhi3 hjaOk hjbOk
    have hgX3 : getSlotD hi3 d.sX = nxt := getSlotD_set_same ..
    have hgR3 : getSlotD hi3 d.sRoot = root := by
      dsimp only [hi3]; rw [getSlotD_set_ne _ _ hXR.symm]
      dsimp only [hi2]; rw [getSlotD_set_ne _ _ hAR.symm]
      dsimp only [hi1]; rw [getSlotD_set_ne _ _ hAR.symm, hRC]
    have hcmpEq : (getSlotD hi3 ja == getSlotD hi3 jb) = (nxt == root) := by
      rcases hJeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hgX3, hgR3]
      · rw [hgX3, hgR3, ext_beq_comm]
    rw [hcmpEq] at st3
    refine ⟨hi3, if nxt == root then exitPc.toUSize else pcC + 1 + 1 + 1 + 1,
      ((st0.trans st1).trans st2).trans st3, ?_, hsz3,
      by dsimp only [hi3]; rw [getSlotD_set_ne _ _ hAX, hgA2], hgX3, ?_⟩
    · split
      · rw [UInt32.toNat_toUSize, hEx]
      · exact hpc4
    · intro s h1 h2
      dsimp only [hi3]; rw [getSlotD_set_ne _ _ h2]
      dsimp only [hi2]; rw [getSlotD_set_ne _ _ h1]
      dsimp only [hi1]; rw [getSlotD_set_ne _ _ h1]
  by_cases h1 : (ld4 mem (indU32Addr base x0).toUSize (indAddr4Ok_lt hsz h0) hsz == root) = true
  · dsimp only [base, root, x0] at h1
    simp only [h1, ↓reduceIte, KernelLinOut.ok.injEq] at hexec
    rcases hexec with ⟨rfl, rfl, rfl⟩
    obtain ⟨hi3, pc3, stH, hpc3, hsz3, hgA3, hgX3, hgO3⟩ :=
      hStepHead pc hi mem hsz rfl (by rwa [← hHdr]) hgB0 hgR0 (by rw [hgX0]; exact h0)
    have hnxt0 : ld4 mem (indU32Addr base (getSlotD hi d.sX)).toUSize
        (indAddr4Ok_lt hsz (by rw [hgX0]; exact h0)) hsz = root := by
      have hcongr := ld4_off_congr (mem := mem) (hsz := hsz)
        (show (indU32Addr base (getSlotD hi d.sX)).toUSize = (indU32Addr base x0).toUSize by
          rw [hgX0])
        (indAddr4Ok_lt hsz (by rw [hgX0]; exact h0)) (indAddr4Ok_lt hsz h0)
      rw [hcongr]; exact beq_iff_eq.mp h1
    simp only [hnxt0, beq_self_eq_true, ↓reduceIte] at hpc3
    refine ⟨pc3, hi3, hpc3, stH, ?_⟩
    have hhi'Sz : (indSetSz hi.size hhi (indSetSz hi.size hhi hi rfl d.sAddr (indU32Addr base x0)
        hsA).1 (indSetSz hi.size hhi hi rfl d.sAddr (indU32Addr base x0) hsA).2
        d.sX root hsX).1.size = hi.size := (indSetSz ..).2
    obtain ⟨hhi3, hns3⟩ := indMeta hsz3 hhi hns
    obtain ⟨hhi', hns'⟩ := indMeta hhi'Sz hhi hns
    refine ind_frameLiveAgree_of_getSlotD hLSz hns3 hhi3 hns' hhi' ?_
    intro s _ _
    rw [ext_indSetSz_get_eq, ext_indSetSz_get_eq]
    by_cases hX : s = d.sX
    · subst hX; simp [hgX3, hnxt0, root]
    · by_cases hA : s = d.sAddr
      · subst hA; simp [beq_eq_false_iff_ne.mpr hAX, hgA3, hgX0, base, x0]
      · simp only [beq_eq_false_iff_ne.mpr hX, beq_eq_false_iff_ne.mpr hA, Bool.false_eq_true,
          ↓reduceIte]
        exact hgO3 s hA hX
  · dsimp only [base, root, x0] at h1
    rw [ite_eq_right h1] at hexec
    obtain ⟨hst, hexec⟩ := ext_dite_ok hexec
    simp only [KernelLinOut.ok.injEq] at hexec
    rcases hexec with ⟨rfl, rfl, rfl⟩
    have hloop : ∀ (rem : Nat) (pcC : USize) (hiC memC : ByteArray)
        (hszC : memC.size = mem.size) (hhiC : hiC.size = hi.size)
        (hpcC : pcC.toNat = fn.entry.toNat + st)
        (hBC : getSlotD hiC d.sBase = base) (hRC : getSlotD hiC d.sRoot = root)
        (hsafeC : indU32PathComp2Safe base root (getSlotD hiC d.sX) rem memC),
        let res := indU32PathComp2Exec base root (getSlotD hiC d.sX) rem memC (hszC ▸ hsz) hsafeC
        ∃ pcEnd hiEnd,
          pcEnd.toNat = fn.entry.toNat + d.exitOff ∧
          LocalSteps P pcC hiC memC pcEnd hiEnd res.2 ∧
          hiEnd.size = hi.size ∧
          getSlotD hiEnd d.sAddr = res.1 ∧ getSlotD hiEnd d.sX = root ∧
          (∀ s, s ≠ d.sAddr → s ≠ d.sX → getSlotD hiEnd s = getSlotD hiC s) := by
      intro rem
      induction rem using Nat.strongRecOn with
      | ind rem ih =>
        intro pcC hiC memC hszC hhiC hpcC hBC hRC hsafeC
        have hszM : memC.size < USize.size := hszC ▸ hsz
        have hxOk := indU32PathComp2Safe_head hsafeC
        have hpos : 0 < rem := by rcases hsafeC with ⟨_, _, _, horb, _⟩; exact horb.1
        obtain ⟨hi3, pc3, stH, hpc3, hsz3, hgA3, hgX3, hgO3⟩ :=
          hStepHead pcC hiC memC hszM hhiC hpcC hBC hRC hxOk
        have hval := indU32PathComp2Safe_ld4_val hszM hsafeC hxOk
        by_cases hgt : 1 < rem
        · have hneR := hval.2 hgt
          have hbf : (ld4 memC (indU32Addr base (getSlotD hiC d.sX)).toUSize
              (indAddr4Ok_lt hszM hxOk) hszM == root) = false := beq_eq_false_iff_ne.mpr hneR
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hpc3
          obtain ⟨hhi3, hns3⟩ := indMeta hsz3 hhi hns
          obtain ⟨hst4, hpc4⟩ := ext_step_st4 hwf hcode hSt hpc3 (by omega) hszM hhi3
            (slotOk_of_lt hns3 hRLt) (slotOk_of_lt hns3 hALt)
            (by rw [hgA3]; exact indAddr4Ok_lt hszM hxOk)
          let mem1 := st4 memC (indU32Addr base (getSlotD hiC d.sX)).toUSize root
            (indAddr4Ok_lt hszM hxOk) hszM
          have hmem1Eq : st4 memC (getSlotD hi3 d.sAddr).toUSize (getSlotD hi3 d.sRoot)
              (by rw [hgA3]; exact indAddr4Ok_lt hszM hxOk) hszM = mem1 := by
            rw [hgO3 d.sRoot hAR.symm hXR.symm, hRC]
            exact st4_off_congr (congrArg UInt64.toUSize hgA3) _ _
          rw [hmem1Eq] at hst4
          have hszM1 : mem1.size = memC.size := by
            unfold mem1 st4; exact ByteArray.size_usetUInt32LE ..
          have st5 := ind_step_jmp hcode hJmp hpc4 (hszM1 ▸ hszM) hhi3
          have hsafe1 := indU32PathComp2Safe_step hszM hgt hsafeC hxOk
          obtain ⟨pcEnd, hiEnd, hpcE, stR, hszE, hgAE, hgXE, hgOE⟩ :=
            ih (rem - 1) (by omega) backPc.toUSize hi3 mem1 (hszM1.trans hszC) hsz3
              (by rw [UInt32.toNat_toUSize, hBack])
              (by rw [hgO3 d.sBase hAB.symm hXB.symm]; exact hBC)
              (by rw [hgO3 d.sRoot hAR.symm hXR.symm]; exact hRC)
              (by rw [hgX3]; exact hsafe1)
          have hexecUnf : indU32PathComp2Exec base root (getSlotD hiC d.sX) rem memC hszM hsafeC =
              indU32PathComp2Exec base root (getSlotD hi3 d.sX) (rem - 1) mem1
                ((hszM1.trans hszC) ▸ hsz) (by rw [hgX3]; exact hsafe1) := by
            conv => lhs; rw [indU32PathComp2Exec]
            simp only [hgt, ↓reduceDIte, hgX3, mem1]
          refine ⟨pcEnd, hiEnd, hpcE, ?_, hszE, ?_, hgXE, ?_⟩
          · rw [hexecUnf]; exact (stH.trans (hst4.trans st5)).trans stR
          · rw [hexecUnf]; exact hgAE
          · intro s h1 h2; rw [hgOE s h1 h2, hgO3 s h1 h2]
        · have hr1 : rem = 1 := by omega
          have hnxtR := hval.1 hr1
          have hbt : (ld4 memC (indU32Addr base (getSlotD hiC d.sX)).toUSize
              (indAddr4Ok_lt hszM hxOk) hszM == root) = true := beq_iff_eq.mpr hnxtR
          simp only [hbt, ↓reduceIte] at hpc3
          have hexecUnf : indU32PathComp2Exec base root (getSlotD hiC d.sX) rem memC hszM hsafeC =
              (indU32Addr base (getSlotD hiC d.sX), memC) := by
            conv => lhs; rw [indU32PathComp2Exec]; simp only [hgt, ↓reduceDIte]
          refine ⟨pc3, hi3, hpc3, ?_, hsz3, ?_, ?_, hgO3⟩
          · rw [hexecUnf]; exact stH
          · rw [hexecUnf]; exact hgA3
          · rw [hgX3]; exact hnxtR
    have hres :
        indU32PathComp2Check base root mem.size.toUInt64 mem hsz rfl x0 1 indChaseFuel ≠ 0 :=
      bne_iff_ne.mp hst
    have horb := (indU32PathComp2Check_orbit (hacc := by decide) (haccPos := by decide) rfl hres).2
    let rem0 := (indU32PathComp2Check base root mem.size.toUInt64 mem hsz rfl
      x0 1 indChaseFuel).toNat - 1 + 1
    obtain ⟨pcEnd, hiEnd, hpcE, stAll, hszE, hgAE, hgXE, hgOE⟩ :=
      hloop rem0 pc hi mem rfl rfl (by rwa [← hHdr]) hgB0 hgR0
        (by rw [hgX0]; exact ⟨mem, hsz, rfl, horb, fun _ _ _ _ _ => rfl⟩)
    have hresEq : indU32PathComp2Exec base root (getSlotD hi d.sX) rem0 mem hsz
        (by rw [hgX0]; exact ⟨mem, hsz, rfl, horb, fun _ _ _ _ _ => rfl⟩) =
        indU32PathComp2Exec base root x0 rem0 mem hsz
          ⟨mem, hsz, rfl, horb, fun _ _ _ _ _ => rfl⟩ := by
      simp only [hgX0]
    rw [hresEq] at stAll hgAE
    refine ⟨pcEnd, hiEnd, hpcE, stAll, ?_⟩
    let res := indU32PathComp2Exec base root x0 rem0 mem hsz
      ⟨mem, hsz, rfl, horb, fun _ _ _ _ _ => rfl⟩
    have hhi'Sz : (indSetSz hi.size hhi (indSetSz hi.size hhi hi rfl d.sAddr res.1 hsA).1
        (indSetSz hi.size hhi hi rfl d.sAddr res.1 hsA).2 d.sX root hsX).1.size = hi.size :=
      (indSetSz ..).2
    obtain ⟨hhiE, hnsE⟩ := indMeta hszE hhi hns
    obtain ⟨hhi', hns'⟩ := indMeta hhi'Sz hhi hns
    refine ind_frameLiveAgree_of_getSlotD hLSz hnsE hhiE hns' hhi' ?_
    intro s _ _
    rw [ext_indSetSz_get_eq, ext_indSetSz_get_eq]
    by_cases hX : s = d.sX
    · subst hX; simp [hgXE, root]
    · by_cases hA : s = d.sAddr
      · subst hA; simp [beq_eq_false_iff_ne.mpr hAX, hgAE, rem0, base, root, x0]
      · simp only [beq_eq_false_iff_ne.mpr hX, beq_eq_false_iff_ne.mpr hA, Bool.false_eq_true,
          ↓reduceIte]
        exact hgOE s hA hX

end LeanQbe.T.FastInterp
