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
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

private abbrev ss_and_all1 := @u64_and_allOnes_eq

private theorem ba2 {a b : Bool} {R : Prop} (h : (a && b) = true)
    (k : a = true → b = true → R) : R :=
  let ⟨ha, hb⟩ := (Bool.and_eq_true a b).mp h; k ha hb

private theorem ba4 {a b c d : Bool} {R : Prop} (h : (a && b && c && d) = true)
    (k : a = true → b = true → c = true → d = true → R) : R :=
  ba2 h fun h1 hd => ba2 h1 fun h2 hc => ba2 h2 fun ha hb => k ha hb hc hd

private theorem ba5 {a b c d e : Bool} {R : Prop} (h : (a && b && c && d && e) = true)
    (k : a = true → b = true → c = true → d = true → e = true → R) : R :=
  ba2 h fun h1 he => ba4 h1 fun ha hb hc hd => k ha hb hc hd he

private theorem ba6 {a b c d e f : Bool} {R : Prop} (h : (a && b && c && d && e && f) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → R) : R :=
  ba2 h fun h1 hf => ba5 h1 fun ha hb hc hd he => k ha hb hc hd he hf

private theorem ba10 {a b c d e f g i j l : Bool} {R : Prop}
    (h : (a && b && c && d && e && f && g && i && j && l) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → g = true →
      i = true → j = true → l = true → R) : R :=
  ba2 h fun h1 hl => ba2 h1 fun h2 hj => ba2 h2 fun h3 hi => ba2 h3 fun h4 hg =>
    ba6 h4 fun ha hb hc hd he hf => k ha hb hc hd he hf hg hi hj hl

private theorem allCons {α : Type} {p : α → Bool} {x : α} {xs : List α} {R : Prop}
    (h : (x :: xs).all p = true) (k : p x = true → xs.all p = true → R) : R :=
  ba2 h k

private theorem all5 {α : Type} {p : α → Bool} {a b c d e : α} {R : Prop}
    (h : [a, b, c, d, e].all p = true)
    (k : p a = true → p b = true → p c = true → p d = true → p e = true → R) : R :=
  allCons h fun ha h => allCons h fun hb h => allCons h fun hc h => allCons h fun hd h =>
    allCons h fun he _ => k ha hb hc hd he

private theorem all6 {α : Type} {p : α → Bool} {a b c d e f : α} {R : Prop}
    (h : [a, b, c, d, e, f].all p = true)
    (k : p a = true → p b = true → p c = true → p d = true → p e = true → p f = true → R) : R :=
  allCons h fun ha h => all5 h fun hb hc hd he hf => k ha hb hc hd he hf

private theorem all7 {α : Type} {p : α → Bool} {a b c d e f g : α} {R : Prop}
    (h : [a, b, c, d, e, f, g].all p = true)
    (k : p a = true → p b = true → p c = true → p d = true → p e = true → p f = true →
      p g = true → R) : R :=
  allCons h fun ha h => all6 h fun hb hc hd he hf hg => k ha hb hc hd he hf hg

private theorem all10 {α : Type} {p : α → Bool} {a b c d e f g i j l : α} {R : Prop}
    (h : [a, b, c, d, e, f, g, i, j, l].all p = true)
    (k : p a = true → p b = true → p c = true → p d = true → p e = true → p f = true →
      p g = true → p i = true → p j = true → p l = true → R) : R :=
  allCons h fun ha h => allCons h fun hb h => allCons h fun hc h => allCons h fun hd h =>
    allCons h fun he h => all5 h fun hf hg hi hj hl => k ha hb hc hd he hf hg hi hj hl

private theorem all11 {α : Type} {p : α → Bool} {a b c d e f g i j l m : α} {R : Prop}
    (h : [a, b, c, d, e, f, g, i, j, l, m].all p = true)
    (k : p a = true → p b = true → p c = true → p d = true → p e = true → p f = true →
      p g = true → p i = true → p j = true → p l = true → p m = true → R) : R :=
  allCons h fun ha h => all10 h fun hb hc hd he hf hg hi hj hl hm =>
    k ha hb hc hd he hf hg hi hj hl hm

private theorem ss_not_eq_false {b : Bool} (h : (!b) = true) : b = false := by
  cases b; rfl; cases h

private theorem ss_lt_add {st k n sz : Nat} (h : st + n < sz) (hk : k ≤ n) : st + k < sz :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hk st) h

private theorem ss_lt_add1 {st k n sz : Nat} (h : st + n < sz) (hk : k + 1 ≤ n) :
    st + k + 1 < sz :=
  Nat.lt_of_le_of_lt (Nat.add_assoc st k 1 ▸ Nat.add_le_add_left hk st) h

private theorem ss_st8_size {mem : ByteArray} {off : USize} {v : UInt64}
    {h : off.toNat + 7 < mem.size} {hsz : mem.size < USize.size} :
    (st8 mem off v h hsz).size = mem.size :=
  ByteArray.size_usetUInt64LE mem off v h

private theorem ss_st4_size {mem : ByteArray} {off : USize} {v : UInt64}
    {h : off.toNat + 3 < mem.size} {hsz : mem.size < USize.size} :
    (st4 mem off v h hsz).size = mem.size :=
  ByteArray.size_usetUInt32LE mem off v.toUInt32 h

private theorem ss_u64_pos_of_ne0 {x : UInt64} (hz : ¬ (x == 0) = true) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h => hz (beq_iff_eq.mpr (UInt64.toNat.inj h))

private theorem ss_u64_sub1_toNat {x : UInt64} (h : 0 < x.toNat) : (x - 1).toNat = x.toNat - 1 :=
  UInt64.toNat_sub_of_le x 1 (UInt64.le_iff_toNat_le.mpr h)

private theorem ss_u64_shr1_sub1 {pp : UInt64} (h : 0 < pp.toNat) :
    ((pp - 1) >>> 1).toNat = (pp.toNat - 1) / 2 := by
  have hm : UInt64.toNat 1 % 64 = 1 := rfl
  rw [UInt64.toNat_shiftRight, hm, ss_u64_sub1_toNat h, Nat.shiftRight_eq_div_pow]

private theorem ss_u64_sub1_lt {x lim : UInt64} (hp : 0 < x.toNat) (hl : x.toNat < lim.toNat) :
    (x - 1).toNat < lim.toNat :=
  (ss_u64_sub1_toNat hp).symm ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hl

private theorem ss_shr1_sub1_lt {pp : UInt64} (h : 0 < pp.toNat) :
    ((pp - 1) >>> 1).toNat < pp.toNat := by
  rw [ss_u64_shr1_sub1 h]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) (Nat.sub_lt h Nat.one_pos)

private theorem ss_add_mask_eq_sub1 (x m : UInt64)
    (hm : m = 0xffffffff ∨ m = 0xffffffffffffffff) :
    (x + m) &&& m = (x - 1) &&& m := by
  have hm64 : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := by decide
  have hm32 : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := by decide
  have hsub : x + (0xffffffffffffffff : UInt64) = x - 1 := by
    apply UInt64.toNat.inj
    rw [UInt64.toNat_add, UInt64.toNat_sub, hm64,
      show (1 : UInt64).toNat = 1 from rfl, Nat.add_comm]
  rcases hm with rfl | rfl
  · rw [← hsub]; apply UInt64.toNat.inj
    rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_add, UInt64.toNat_add, hm32, hm64,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩, Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩,
      show 2 ^ 64 - 1 = (2 ^ 32 - 1) + 2 ^ 32 * (2 ^ 32 - 1) by decide,
      ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  · rw [ss_and_all1, ss_and_all1, hsub]

private theorem sortCommArg?_spec {a b key out : Slot}
    (h : sortCommArg? a b key = some out) :
    (a = key ∧ b = out ∧ out ≠ key) ∨ (b = key ∧ a = out ∧ out ≠ key) := by
  unfold sortCommArg? at h
  by_cases h1 : (a == key && b != key) = true
  · rw [ite_eq_left h1] at h; cases h
    exact ba2 h1 fun ha hb => Or.inl ⟨beq_iff_eq.mp ha, rfl, bne_iff_ne.mp hb⟩
  · rw [ite_eq_right h1] at h
    by_cases h2 : (b == key && a != key) = true
    · rw [ite_eq_left h2] at h; cases h
      exact ba2 h2 fun hb ha => Or.inr ⟨beq_iff_eq.mp hb, rfl, bne_iff_ne.mp ha⟩
    · rw [ite_eq_right h2] at h; cases h

private def StepSetOut (P : Prog) (fn : FnInfo) (k : Nat) (pc : USize) (hi mem : ByteArray)
    (d : Slot) (v : UInt64) : Prop :=
  ∃ (pc' : USize) (hi' : ByteArray),
    LocalSteps P pc hi mem pc' hi' mem ∧ pc'.toNat = fn.entry.toNat + k ∧
    hi'.size = hi.size ∧ ∀ u : Slot, getSlotD hi' u = if u = d then v else getSlotD hi u

private theorem mk_stepSet {P : Prog} {fn : FnInfo} {k : Nat} {pc : USize} {hi mem : ByteArray}
    {d : Slot} {v : UInt64} {hd : Frame.SlotOk hi d} {hhi : hi.size < USize.size}
    (h : LocalSteps P pc hi mem (pc + 1) (Frame.set hi d v hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + k) :
    StepSetOut P fn k pc hi mem d v :=
  ⟨pc + 1, Frame.set hi d v hd hhi, h.1, h.2, Frame.set_size hi d v hd hhi,
    fun _ => getSlotD_set hd hhi⟩

private theorem get_eq {hi hi' : ByteArray} {d : Slot} {v : UInt64}
    (hg : ∀ u, getSlotD hi' u = if u = d then v else getSlotD hi u) : getSlotD hi' d = v :=
  (hg d).trans (ite_eq_left rfl)

private theorem get_ne {hi hi' : ByteArray} {d s : Slot} {v : UInt64}
    (hg : ∀ u, getSlotD hi' u = if u = d then v else getSlotD hi u) (hne : s ≠ d) :
    getSlotD hi' s = getSlotD hi s :=
  (hg s).trans (ite_eq_right hne)

private theorem pres_of_dead {hi0 hi hi' : ByteArray} {row : Array Bool} {d : Slot} {v : UInt64}
    (hg : ∀ u, getSlotD hi' u = if u = d then v else getSlotD hi u)
    (hd : row.getD d.toNat false = false)
    (hp : ∀ u : Slot, row.getD u.toNat false = true → getSlotD hi u = getSlotD hi0 u) :
    ∀ u : Slot, row.getD u.toNat false = true → getSlotD hi' u = getSlotD hi0 u :=
  fun u hlv =>
    have hne : u ≠ d := fun h => by rw [h, hd] at hlv; cases hlv
    (get_ne hg hne).trans (hp u hlv)

private theorem pres_of_ne {hi0 hi hi' : ByteArray} {row : Array Bool} {sEx d : Slot} {v : UInt64}
    (hg : ∀ u, getSlotD hi' u = if u = d then v else getSlotD hi u)
    (hd : d = sEx ∨ row.getD d.toNat false = false)
    (hp : ∀ u : Slot, u ≠ sEx → row.getD u.toNat false = true → getSlotD hi u = getSlotD hi0 u) :
    ∀ u : Slot, u ≠ sEx → row.getD u.toNat false = true → getSlotD hi' u = getSlotD hi0 u :=
  fun u hu hlv =>
    have hne : u ≠ d := match hd with
      | Or.inl h => h ▸ hu
      | Or.inr h => fun he => by rw [he, h] at hlv; cases hlv
    (get_ne hg hne).trans (hp u hu hlv)

private theorem step_shlI {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    {k : Nat} {d s : Slot} {sh : UInt8} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.shlI d s sh 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hs : Frame.SlotOk hi s) :
    StepSetOut P fn (k + 1) pc hi mem d (getSlotD hi s <<< sh.toUInt64) :=
  mk_stepSet <| kp_step_seq hwf hcode hk hpc hk1 hmem hhi rfl ⟨hd, hs⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [getSlotD_eq hs hhi, u64_and_allOnes_eq])

private theorem step_lshrI {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    {k : Nat} {d s : Slot} {sh : UInt8} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.lshrI d s sh))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hs : Frame.SlotOk hi s) :
    StepSetOut P fn (k + 1) pc hi mem d (getSlotD hi s >>> sh.toUInt64) :=
  mk_stepSet <| kp_step_lshrI hwf hcode hk hpc hk1 hmem hhi hd hs

private theorem step_addM_comm {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    {k : Nat} {d a b key base : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.addM d a b 0xffffffffffffffff))
    (hm : sortCommArg? a b key = some base)
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hkey : Frame.SlotOk hi key) (hbase : Frame.SlotOk hi base) :
    StepSetOut P fn (k + 1) pc hi mem d (getSlotD hi base + getSlotD hi key) := by
  rcases sortCommArg?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · have h := mk_stepSet <| kp_step_addM64 hwf hcode hk hpc hk1 hmem hhi hd hkey hbase
    rwa [UInt64.add_comm] at h
  · exact mk_stepSet <| kp_step_addM64 hwf hcode hk hpc hk1 hmem hhi hd hbase hkey

private theorem step_mov {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    {k : Nat} {d s : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.mov d s))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hs : Frame.SlotOk hi s) :
    StepSetOut P fn (k + 1) pc hi mem d (getSlotD hi s) :=
  mk_stepSet <| kp_step_mov hwf hcode hk hpc hk1 hmem hhi hd hs

private theorem step_ld4x0 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    {k : Nat} {d b i : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.ld4x d b i 0 0xffffffff))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b) (hiS : Frame.SlotOk hi i)
    {base idx : UInt64} (hbE : getSlotD hi b = base) (hiE : getSlotD hi i = idx)
    (hfit : (base + (idx <<< 2)).toUSize.toNat + 3 < mem.size) :
    StepSetOut P fn (k + 1) pc hi mem d (ld4 mem (base + (idx <<< 2)).toUSize hfit hmem) := by
  have hfit' : (getSlotD hi b + (getSlotD hi i <<< 2)).toUSize.toNat + 3 < mem.size := by
    rw [hbE, hiE]; exact hfit
  have h := mk_stepSet <| kp_step_ld4x0 hwf hcode hk hpc hk1 hmem hhi hd hb hiS hfit'
  rwa [ld4_off_congr (by rw [hbE, hiE]) hfit' hfit] at h

private theorem step_subI1 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    {k : Nat} {d s : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.subI d s 1 0xffffffffffffffff) ∨
      slice[k]? = some (.addI d s 0xffffffffffffffff 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hs : Frame.SlotOk hi s) :
    StepSetOut P fn (k + 1) pc hi mem d (getSlotD hi s - 1) := by
  rcases hk with hsub | hadd
  · exact mk_stepSet <| kp_step_seq hwf hcode hsub hpc hk1 hmem hhi rfl ⟨hd, hs⟩
      (by dsimp only [vmStep0, VM.stepSafeAux]; rw [getSlotD_eq hs hhi, u64_and_allOnes_eq])
  · exact mk_stepSet <| kp_step_seq hwf hcode hadd hpc hk1 hmem hhi rfl ⟨hd, hs⟩
      (by dsimp only [vmStep0, VM.stepSafeAux]
          rw [getSlotD_eq hs hhi, ss_add_mask_eq_sub1 _ _ (Or.inr rfl), u64_and_allOnes_eq])

private theorem ss_and_u32_of_lt {x : UInt64} (hx : x.toNat < 2 ^ 32) :
    x &&& 0xffffffff = x :=
  UInt64.toNat.inj (by
    rw [UInt64.toNat_and]; change x.toNat &&& (2 ^ 32 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx])

private theorem step_st8 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    {k : Nat} {v a : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.st8 v a))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hv : Frame.SlotOk hi v) (ha : Frame.SlotOk hi a)
    {addr val : UInt64} (haE : getSlotD hi a = addr) (hvE : getSlotD hi v = val)
    (hfit : addr.toUSize.toNat + 7 < mem.size) :
    ∃ pc' : USize,
      LocalSteps P pc hi mem pc' hi (st8 mem addr.toUSize val hfit hmem) ∧
      pc'.toNat = fn.entry.toNat + (k + 1) := by
  have hA : Frame.get hi a ha hhi = addr := (getSlotD_eq ha hhi).symm.trans haE
  have hfit' : (Frame.get hi a ha hhi).toUSize.toNat + 7 < mem.size := hA.symm ▸ hfit
  have h := kp_step_seq (mem' := st8 mem addr.toUSize val hfit hmem)
    hwf hcode hk hpc hk1 hmem hhi rfl ⟨hv, ha, fun _ _ => hfit'⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [dite_eq_right Bool.false_ne_true, ← getSlotD_eq hv hhi, hvE]
        exact congrArg (fun m => VM.LoopOut.next (pc + 1) hi m ⟨[], [], 0, 0⟩)
          (st8_off_congr (congrArg UInt64.toUSize hA) hfit' hfit))
  exact ⟨pc + 1, h.1, h.2⟩

private theorem step_ld8 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    {k : Nat} {d a : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.ld8 d a 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a)
    {addr : UInt64} (haE : getSlotD hi a = addr)
    (hfit : addr.toUSize.toNat + 7 < mem.size) :
    StepSetOut P fn (k + 1) pc hi mem d (ld8 mem addr.toUSize hfit hmem) := by
  have hA : Frame.get hi a ha hhi = addr := (getSlotD_eq ha hhi).symm.trans haE
  have hfit' : (Frame.get hi a ha hhi).toUSize.toNat + 7 < mem.size := hA.symm ▸ hfit
  exact mk_stepSet <| kp_step_seq hwf hcode hk hpc hk1 hmem hhi rfl ⟨hd, ha, fun _ _ => hfit'⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [ld8_off_congr (congrArg UInt64.toUSize hA) hfit' hfit, u64_and_allOnes_eq])

private theorem step_jeqI0_t {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    {k : Nat} {s : Slot} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.jeqI s 0 tgt))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hs : Frame.SlotOk hi s)
    (hz : (getSlotD hi s == 0) = true) :
    LocalSteps P pc hi mem tgt.toUSize hi mem ∧ tgt.toUSize.toNat = tgt.toNat := by
  obtain ⟨hst, _⟩ := kp_step_jeqI hwf hcode hk hpc hk1 hmem hhi hs
  rw [ite_eq_left hz] at hst; exact ⟨hst, UInt32.toNat_toUSize tgt⟩

private theorem step_jeqI0_f {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    {k : Nat} {s : Slot} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.jeqI s 0 tgt))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hs : Frame.SlotOk hi s)
    (hz : ¬ (getSlotD hi s == 0) = true) :
    ∃ pc' : USize, LocalSteps P pc hi mem pc' hi mem ∧ pc'.toNat = fn.entry.toNat + (k + 1) := by
  obtain ⟨hst, hpc1⟩ := kp_step_jeqI hwf hcode hk hpc hk1 hmem hhi hs
  rw [ite_eq_right hz] at hst; exact ⟨pc + 1, hst, hpc1⟩

private theorem step_jult_br {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    {k : Nat} {a b : Slot} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.jult a b tgt))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    (getSlotD hi a < getSlotD hi b →
      LocalSteps P pc hi mem tgt.toUSize hi mem ∧ tgt.toUSize.toNat = tgt.toNat) ∧
    (¬ getSlotD hi a < getSlotD hi b →
      ∃ pc' : USize, LocalSteps P pc hi mem pc' hi mem ∧ pc'.toNat = fn.entry.toNat + (k + 1)) := by
  obtain ⟨hst, hpc1⟩ := kp_step_jult hwf hcode hk hpc hk1 hmem hhi ha hb
  exact ⟨fun h => by rw [ite_eq_left h] at hst; exact ⟨hst, UInt32.toNat_toUSize tgt⟩,
    fun h => by rw [ite_eq_right h] at hst; exact ⟨pc + 1, hst, hpc1⟩⟩

private theorem step_jmp {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hcode : SliceCode P fn slice)
    {k : Nat} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.jmp tgt)) (hpc : pc.toNat = fn.entry.toNat + k)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) :
    LocalSteps P pc hi mem tgt.toUSize hi mem ∧ tgt.toUSize.toNat = tgt.toNat :=
  ⟨kp_step_jmp hcode hk hpc hmem hhi, UInt32.toNat_toUSize tgt⟩

private theorem step_subI1_mask {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    {k : Nat} {d s : Slot} {m : UInt64} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.subI d s 1 m) ∨
      (slice[k]? = some (.addI d s m m) ∧ (m = 0xffffffff ∨ m = 0xffffffffffffffff)))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hs : Frame.SlotOk hi s) :
    StepSetOut P fn (k + 1) pc hi mem d ((getSlotD hi s - 1) &&& m) := by
  rcases hk with hsub | ⟨hadd, hm⟩
  · exact mk_stepSet <| kp_step_seq hwf hcode hsub hpc hk1 hmem hhi rfl ⟨hd, hs⟩
      (by dsimp only [vmStep0, VM.stepSafeAux]; rw [getSlotD_eq hs hhi])
  · exact mk_stepSet <| kp_step_seq hwf hcode hadd hpc hk1 hmem hhi rfl ⟨hd, hs⟩
      (by dsimp only [vmStep0, VM.stepSafeAux]; rw [getSlotD_eq hs hhi, ss_add_mask_eq_sub1 _ _ hm])

private theorem step_juge_br {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    {k : Nat} {a b : Slot} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.juge a b tgt))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    (getSlotD hi b ≤ getSlotD hi a →
      LocalSteps P pc hi mem tgt.toUSize hi mem ∧ tgt.toUSize.toNat = tgt.toNat) ∧
    (¬ getSlotD hi b ≤ getSlotD hi a →
      ∃ pc' : USize, LocalSteps P pc hi mem pc' hi mem ∧ pc'.toNat = fn.entry.toNat + (k + 1)) := by
  obtain ⟨hst, hpc1⟩ := kp_step_br (pc' := if getSlotD hi b ≤ getSlotD hi a then tgt.toUSize
      else pc + 1) hwf hcode hk hpc hk1 hmem hhi rfl ⟨ha, hb⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi])
  exact ⟨fun h => by rw [ite_eq_left h] at hst; exact ⟨hst, UInt32.toNat_toUSize tgt⟩,
    fun h => by rw [ite_eq_right h] at hst; exact ⟨pc + 1, hst, hpc1⟩⟩

private theorem step_ld8x0 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    {k : Nat} {d b i : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.ld8x d b i 0 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b) (hiS : Frame.SlotOk hi i)
    (hfit : (getSlotD hi b + (getSlotD hi i <<< 3)).toUSize.toNat + 7 < mem.size) :
    StepSetOut P fn (k + 1) pc hi mem d
      (ld8 mem (getSlotD hi b + (getSlotD hi i <<< 3)).toUSize hfit hmem) := by
  have hAddr : Frame.get hi b hb hhi + (Frame.get hi i hiS hhi <<< 3) + (0 : UInt64) =
      getSlotD hi b + (getSlotD hi i <<< 3) := by
    rw [UInt64.add_zero, ← getSlotD_eq hb hhi, ← getSlotD_eq hiS hhi]
  exact mk_stepSet <| kp_step_seq hwf hcode hk hpc hk1 hmem hhi rfl
    ⟨hd, hb, hiS, fun _ _ _ => by rwa [hAddr]⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [ld8_off_congr (congrArg UInt64.toUSize hAddr) (by rwa [hAddr]) hfit,
          u64_and_allOnes_eq])

private theorem step_st4x0 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    {k : Nat} {v b i : Slot} {pc : USize} {hi mem : ByteArray}
    (hk : slice[k]? = some (.st4x v b i 0))
    (hpc : pc.toNat = fn.entry.toNat + k) (hk1 : k + 1 < slice.size)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hv : Frame.SlotOk hi v) (hb : Frame.SlotOk hi b) (hiS : Frame.SlotOk hi i)
    {val base idx : UInt64} (hvE : getSlotD hi v = val)
    (hbE : getSlotD hi b = base) (hiE : getSlotD hi i = idx)
    (hfit : (base + (idx <<< 2)).toUSize.toNat + 3 < mem.size) :
    ∃ pc' : USize,
      LocalSteps P pc hi mem pc' hi (st4 mem (base + (idx <<< 2)).toUSize val hfit hmem) ∧
      pc'.toNat = fn.entry.toNat + (k + 1) := by
  have hEq : getSlotD hi b + (getSlotD hi i <<< 2) + (0 : UInt64) = base + (idx <<< 2) := by
    rw [UInt64.add_zero, hbE, hiE]
  have hfit0 :
      (getSlotD hi b + (getSlotD hi i <<< 2) + (0 : UInt64)).toUSize.toNat + 3 < mem.size :=
    hEq.symm ▸ hfit
  obtain ⟨h1, h2⟩ := kp_step_st4x hwf hcode hk hpc hk1 hmem hhi hv hb hiS hfit0
  rw [hvE, st4_off_congr (congrArg UInt64.toUSize hEq) hfit0 hfit] at h1
  exact ⟨pc + 1, h1, h2⟩

/-- Extracted single-iteration contract for a validated insertion-sort `SortShiftDesc`. -/
private def SortShiftContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : SortShiftDesc) : Prop :=
  desc.heapSiftUp? = none ∧
  (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat ∧
  desc.sJ.toNat < fn.numSlots.toNat ∧ desc.sBase.toNat < fn.numSlots.toNat ∧
  desc.sVal.toNat < fn.numSlots.toNat ∧ desc.sKey.toNat < fn.numSlots.toNat ∧
  (∀ (pc : USize) (hi mem : ByteArray) (lim : UInt64)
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
          LocalSteps P pc hi mem pcE hiE mem1 ∧ hiE.size = hi.size ∧
          getSlotD hiE desc.sJ = 0 ∧
          (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ desc.sJ →
            (liveIn.getD desc.exitOff #[]).getD u.toNat false = true →
            getSlotD hiE u = getSlotD hi u)
      else
        have hmem1Sz : mem1.size = mem.size := ss_st8_size
        have hj1Pos : 0 < j1.toNat := ss_u64_pos_of_ne0 hz
        have hjm1Lt : (j1 - 1).toNat < lim.toNat :=
          ss_u64_sub1_lt hj1Pos (ss_u64_sub1_lt hjPos hjLt)
        let v := ld8 mem1 (base + ((j1 - 1) <<< 3)).toUSize
          (sortShift_addr_ok (hmem1Sz ▸ hsz) (hmem1Sz ▸ hfit) hjm1Lt) (hmem1Sz ▸ hsz)
        let k := v >>> desc.sh.toUInt64
        if key < k then
          ∃ pcN hiN, pcN.toNat = fn.entry.toNat + desc.headerOff ∧
            LocalSteps P pc hi mem pcN hiN mem1 ∧ hiN.size = hi.size ∧
            getSlotD hiN desc.sJ = j1 ∧ getSlotD hiN desc.sBase = base ∧
            getSlotD hiN desc.sVal = v ∧ getSlotD hiN desc.sKey = key ∧
            (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ desc.sJ →
              (liveIn.getD desc.exitOff #[]).getD u.toNat false = true →
              getSlotD hiN u = getSlotD hi u)
        else
          ∃ pcE hiE, pcE.toNat = fn.entry.toNat + desc.exitOff ∧
            LocalSteps P pc hi mem pcE hiE mem1 ∧ hiE.size = hi.size ∧
            getSlotD hiE desc.sJ = j1 ∧
            (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ desc.sJ →
              (liveIn.getD desc.exitOff #[]).getD u.toNat false = true →
              getSlotD hiE u = getSlotD hi u))

private theorem checkSortShiftInsAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : SortShiftDesc}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hchk : checkSortShiftInsAt fn slice liveIn st = some desc) :
    SortShiftContract P fn liveIn desc := by
  refine checkSortShiftInsAt_unpack hchk fun sJ0 sBase1 sVal3 sKey10 tA0 tA1 a1 b1
      tV5 tV6d tV7d a7 b7 tK9 sh exitPc backPc hst11 heLe
      hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hm1 hm7 hcond hdEq => ?_
  rw [hdEq]
  refine ba5 hcond fun hPcs hBds hCoreD hTmpD hDead =>
    ba4 hPcs fun hFall _ hBackPcB hExSzB =>
    all10 hBds fun hJLtB hBLtB hVLtB hKLtB htA0LtB htA1B htV5B htV6B htV7B htK9B =>
    ba6 hCoreD fun hJBB hJVB hJKB hBVB hBKB hVKB =>
    ba6 hTmpD fun hT1 hT2 hT3 hT4 hT5 hT6 =>
    ba4 hT1 fun hT1a hT1b hT1c hT1d => ba4 hT1a fun hT10 hT11 hT12 hT13 =>
    ba4 hT10 fun hT00 hT01 hT02 hT03 => ba4 hT00 fun hT0a hT0b hT0c hT0d =>
    ba4 hT0a fun htA0J htA0B htA0V htA0K =>
    all7 hDead fun hDV hDA0 hDA1 hDV5 hDV6 hDV7 hDK9 => ?_
  have hBackPc := beq_iff_eq.mp hBackPcB; have hExSz := beq_iff_eq.mp hExSzB
  have hJLt := of_decide_eq_true hJLtB; have hBLt := of_decide_eq_true hBLtB
  have hVLt := of_decide_eq_true hVLtB; have hKLt := of_decide_eq_true hKLtB
  have htA0Lt := of_decide_eq_true htA0LtB; have htA1Lt := of_decide_eq_true htA1B
  have htV5Lt := of_decide_eq_true htV5B; have htV6Lt := of_decide_eq_true htV6B
  have htV7Lt := of_decide_eq_true htV7B; have htK9Lt := of_decide_eq_true htK9B
  have hJB := bne_iff_ne.mp hJBB; have hJV := bne_iff_ne.mp hJVB
  have hJK := bne_iff_ne.mp hJKB; have hBV := bne_iff_ne.mp hBVB
  have hVK := bne_iff_ne.mp hVKB
  have hA0J := bne_iff_ne.mp htA0J; have hA0B := bne_iff_ne.mp htA0B
  have hA0V := bne_iff_ne.mp htA0V; have hA0K := bne_iff_ne.mp htA0K
  have hA1J := bne_iff_ne.mp hT0b; have hA1B := bne_iff_ne.mp hT0c
  have hA1V := bne_iff_ne.mp hT0d; have hA1K := bne_iff_ne.mp hT01
  have hV5J := bne_iff_ne.mp hT02; have hV5B := bne_iff_ne.mp hT03
  have hV5K := bne_iff_ne.mp hT11; have hV6J := bne_iff_ne.mp hT12
  have hV6B := bne_iff_ne.mp hT13; have hV6K := bne_iff_ne.mp hT1b
  have hV7J := bne_iff_ne.mp hT1c; have hV7B := bne_iff_ne.mp hT1d
  have hV7K := bne_iff_ne.mp hT2; have hK9J := bne_iff_ne.mp hT3
  have hK9B := bne_iff_ne.mp hT4; have hK9V := bne_iff_ne.mp hT5
  have hK9K := bne_iff_ne.mp hT6
  have hdV := ss_not_eq_false hDV; have hdA0 := ss_not_eq_false hDA0
  have hdA1 := ss_not_eq_false hDA1; have hdV5 := ss_not_eq_false hDV5
  have hdV6 := ss_not_eq_false hDV6; have hdV7 := ss_not_eq_false hDV7
  have hdK9 := ss_not_eq_false hDK9
  refine ⟨rfl, hExSz, hJLt, hBLt, hVLt, hKLt, ?_⟩
  intro pc hi mem lim hsz hhi hns hpc hfit hjPos hjLt
  let j := getSlotD hi sJ0; let base := getSlotD hi sBase1
  let val := getSlotD hi sVal3; let key := getSlotD hi sKey10
  have hsh3 : (3 : UInt8).toUInt64 = 3 := rfl
  -- Step 0: shlI tA0, sJ0, 3
  obtain ⟨pc1, hi1, st0, hpc1, hsz1, hg1⟩ := step_shlI hwf hcode hs0 hpc
    (ss_lt_add hst11 (by decide)) hsz hhi (slotOk_of_lt hns htA0Lt) (slotOk_of_lt hns hJLt)
  rw [hsh3] at hg1
  have hns1 := hsz1.symm ▸ hns; have hhi1 := hsz1.symm ▸ hhi
  -- Step 1: addM tA1, a1, b1
  obtain ⟨pc2, hi2, st1, hpc2, hsz2, hg2⟩ := step_addM_comm hwf hcode hs1 hm1 hpc1
    (ss_lt_add1 hst11 (by decide)) hsz hhi1 (slotOk_of_lt hns1 htA1Lt)
    (slotOk_of_lt hns1 htA0Lt) (slotOk_of_lt hns1 hBLt)
  have hsz2' := hsz2.trans hsz1; have hns2 := hsz2'.symm ▸ hns; have hhi2 := hsz2'.symm ▸ hhi
  have hA1_2 : getSlotD hi2 tA1 = base + (j <<< 3) := by
    rw [get_eq hg2, get_ne hg1 hA0B.symm, get_eq hg1]
  -- Step 2: subI sJ0, sJ0, 1
  obtain ⟨pc3, hi3, st2, hpc3, hsz3, hg3⟩ := step_subI1 hwf hcode hs2 hpc2
    (ss_lt_add1 hst11 (by decide)) hsz hhi2 (slotOk_of_lt hns2 hJLt) (slotOk_of_lt hns2 hJLt)
  have hsz3' := hsz3.trans hsz2'; have hns3 := hsz3'.symm ▸ hns; have hhi3 := hsz3'.symm ▸ hhi
  have hJ3 : getSlotD hi3 sJ0 = j - 1 := by
    rw [get_eq hg3, get_ne hg2 hA1J.symm, get_ne hg1 hA0J.symm]
  have hA1_3 : getSlotD hi3 tA1 = base + (j <<< 3) := (get_ne hg3 hA1J).trans hA1_2
  have hV3 : getSlotD hi3 sVal3 = val := by
    rw [get_ne hg3 hJV.symm, get_ne hg2 hA1V.symm, get_ne hg1 hA0V.symm]
  -- Step 3: st8 sVal3, tA1
  obtain ⟨pc4, st3, hpc4⟩ := step_st8 hwf hcode hs3 hpc3 (ss_lt_add1 hst11 (by decide))
    hsz hhi3 (slotOk_of_lt hns3 hVLt) (slotOk_of_lt hns3 htA1Lt) hA1_3 hV3
    (sortShift_addr_ok hsz hfit hjLt)
  let mem1 := st8 mem (base + (j <<< 3)).toUSize val (sortShift_addr_ok hsz hfit hjLt) hsz
  have hmem1Sz : mem1.size = mem.size := ss_st8_size
  have hszM1 := hmem1Sz.symm ▸ hsz
  have h03 := ((st0.trans st1).trans st2).trans st3
  have hPres3 : ∀ u : Slot, u ≠ sJ0 →
      (liveIn.getD (exitPc.toNat - fn.entry.toNat) #[]).getD u.toNat false = true →
      getSlotD hi3 u = getSlotD hi u :=
    pres_of_ne hg3 (Or.inl rfl) <| pres_of_ne hg2 (Or.inr hdA1) <|
      pres_of_ne hg1 (Or.inr hdA0) fun _ _ _ => rfl
  -- Step 4: jeqI sJ0, 0, exitPc
  by_cases hz : (j - 1 == 0) = true
  · rw [dite_eq_left hz]
    obtain ⟨st4, hpc5⟩ := step_jeqI0_t hwf hcode hs4 hpc4 (ss_lt_add1 hst11 (by decide))
      hszM1 hhi3 (slotOk_of_lt hns3 hJLt) (hJ3.symm ▸ hz)
    exact ⟨exitPc.toUSize, hi3, hpc5.trans (Nat.add_sub_of_le heLe).symm, h03.trans st4,
      hsz3', hJ3.trans (beq_iff_eq.mp hz), fun u _ => hPres3 u⟩
  · rw [dite_eq_right hz]
    obtain ⟨pc5, st4, hpc5⟩ := step_jeqI0_f hwf hcode hs4 hpc4 (ss_lt_add1 hst11 (by decide))
      hszM1 hhi3 (slotOk_of_lt hns3 hJLt) (hJ3.symm ▸ hz)
    have h04 := h03.trans st4
    -- Step 5: subI tV5, sJ0, 1
    obtain ⟨pc6, hi5, st5, hpc6, hsz5, hg5⟩ := step_subI1 hwf hcode hs5 hpc5
      (ss_lt_add1 hst11 (by decide)) hszM1 hhi3 (slotOk_of_lt hns3 htV5Lt) (slotOk_of_lt hns3 hJLt)
    have hsz5' := hsz5.trans hsz3'; have hns5 := hsz5'.symm ▸ hns; have hhi5 := hsz5'.symm ▸ hhi
    have hV5_5 : getSlotD hi5 tV5 = j - 1 - 1 := (get_eq hg5).trans (congrArg (· - 1) hJ3)
    -- Step 6: shlI tV6d, tV5, 3
    obtain ⟨pc7, hi6, st6, hpc7, hsz6, hg6⟩ := step_shlI hwf hcode hs6 hpc6
      (ss_lt_add1 hst11 (by decide)) hszM1 hhi5
      (slotOk_of_lt hns5 htV6Lt) (slotOk_of_lt hns5 htV5Lt)
    have hsz6' := hsz6.trans hsz5'; have hns6 := hsz6'.symm ▸ hns; have hhi6 := hsz6'.symm ▸ hhi
    have hV6_6 : getSlotD hi6 tV6d = (j - 1 - 1) <<< 3 := by
      rw [get_eq hg6, hV5_5, hsh3]
    have hB6 : getSlotD hi6 sBase1 = base := by
      rw [get_ne hg6 hV6B.symm, get_ne hg5 hV5B.symm, get_ne hg3 hJB.symm,
        get_ne hg2 hA1B.symm, get_ne hg1 hA0B.symm]
    -- Step 7: addM tV7d, a7, b7
    obtain ⟨pc8, hi7, st7, hpc8, hsz7, hg7⟩ := step_addM_comm hwf hcode hs7 hm7 hpc7
      (ss_lt_add1 hst11 (by decide)) hszM1 hhi6 (slotOk_of_lt hns6 htV7Lt)
      (slotOk_of_lt hns6 htV6Lt) (slotOk_of_lt hns6 hBLt)
    have hsz7' := hsz7.trans hsz6'; have hns7 := hsz7'.symm ▸ hns; have hhi7 := hsz7'.symm ▸ hhi
    have hV7_7 : getSlotD hi7 tV7d = base + ((j - 1 - 1) <<< 3) := by
      rw [get_eq hg7, hB6, hV6_6]
    -- Step 8: ld8 sVal3, tV7d
    have hjm1Lt := ss_u64_sub1_lt (ss_u64_pos_of_ne0 hz) (ss_u64_sub1_lt hjPos hjLt)
    have hfit8 := sortShift_addr_ok hszM1 (hmem1Sz.symm ▸ hfit) hjm1Lt
    obtain ⟨pc9, hi8, st8s, hpc9, hsz8, hg8⟩ := step_ld8 hwf hcode hs8 hpc8
      (ss_lt_add1 hst11 (by decide)) hszM1 hhi7 (slotOk_of_lt hns7 hVLt)
      (slotOk_of_lt hns7 htV7Lt) hV7_7 hfit8
    have hsz8' := hsz8.trans hsz7'; have hns8 := hsz8'.symm ▸ hns; have hhi8 := hsz8'.symm ▸ hhi
    let v := ld8 mem1 (base + ((j - 1 - 1) <<< 3)).toUSize hfit8 hszM1
    -- Step 9: lshrI tK9, sVal3, sh
    obtain ⟨pc10, hi9, st9, hpc10, hsz9, hg9⟩ := step_lshrI hwf hcode hs9 hpc9
      (ss_lt_add1 hst11 (by decide)) hszM1 hhi8 (slotOk_of_lt hns8 htK9Lt) (slotOk_of_lt hns8 hVLt)
    have hsz9' := hsz9.trans hsz8'; have hns9 := hsz9'.symm ▸ hns; have hhi9 := hsz9'.symm ▸ hhi
    have hK9_9 : getSlotD hi9 tK9 = v >>> sh.toUInt64 := by rw [get_eq hg9, get_eq hg8]
    have hKey9 : getSlotD hi9 sKey10 = key := by
      rw [get_ne hg9 hK9K.symm, get_ne hg8 hVK.symm, get_ne hg7 hV7K.symm, get_ne hg6 hV6K.symm,
        get_ne hg5 hV5K.symm, get_ne hg3 hJK.symm, get_ne hg2 hA1K.symm, get_ne hg1 hA0K.symm]
    have hJ9 : getSlotD hi9 sJ0 = j - 1 := by
      rw [get_ne hg9 hK9J.symm, get_ne hg8 hJV, get_ne hg7 hV7J.symm,
        get_ne hg6 hV6J.symm, get_ne hg5 hV5J.symm, hJ3]
    have hB9 : getSlotD hi9 sBase1 = base := by
      rw [get_ne hg9 hK9B.symm, get_ne hg8 hBV, get_ne hg7 hV7B.symm, hB6]
    have hPres9 := pres_of_ne hg9 (Or.inr hdK9) <| pres_of_ne hg8 (Or.inr hdV) <|
      pres_of_ne hg7 (Or.inr hdV7) <| pres_of_ne hg6 (Or.inr hdV6) <|
      pres_of_ne hg5 (Or.inr hdV5) hPres3
    have h09 := ((((h04.trans st5).trans st6).trans st7).trans st8s).trans st9
    -- Step 10: jult sKey10, tK9, backPc
    have hbr := step_jult_br hwf hcode hs10 hpc10 (ss_lt_add1 hst11 (by decide)) hszM1 hhi9
      (slotOk_of_lt hns9 hKLt) (slotOk_of_lt hns9 htK9Lt)
    by_cases hlt : key < v >>> sh.toUInt64
    · rw [ite_eq_left hlt]
      obtain ⟨st10, hpc11⟩ := hbr.1 (by rw [hKey9, hK9_9]; exact hlt)
      exact ⟨backPc.toUSize, hi9, hpc11.trans hBackPc, h09.trans st10, hsz9',
        hJ9, hB9, (get_ne hg9 hK9V.symm).trans (get_eq hg8), hKey9, fun u _ => hPres9 u⟩
    · rw [ite_eq_right hlt]
      obtain ⟨pc11, st10, hpc11⟩ := hbr.2 (by rw [hKey9, hK9_9]; exact hlt)
      rcases sortShiftFallOk_spec hFall with hEq11 | hj11
      · exact ⟨pc11, hi9, hpc11.trans (congrArg (fn.entry.toNat + ·) hEq11.symm),
          h09.trans st10, hsz9', hJ9, fun u _ => hPres9 u⟩
      · obtain ⟨st11, hpc12⟩ := step_jmp hcode hj11 hpc11 hszM1 hhi9
        exact ⟨exitPc.toUSize, hi9, hpc12.trans (Nat.add_sub_of_le heLe).symm,
          (h09.trans st10).trans st11, hsz9', hJ9, fun u _ => hPres9 u⟩

private theorem sortShiftCore_congr {b1 b2 k1 k2 lim j1 j2 v1 v2 : UInt64} {sh : UInt8}
    {mem : ByteArray} {hsz1 hsz2 : mem.size < USize.size}
    {hf1 : b1.toNat + lim.toNat * 8 ≤ mem.size} {hf2 : b2.toNat + lim.toNat * 8 ≤ mem.size}
    {hp1 : 0 < j1.toNat} {hp2 : 0 < j2.toNat}
    {hl1 : j1.toNat < lim.toNat} {hl2 : j2.toNat < lim.toNat}
    (hb : b1 = b2) (hk : k1 = k2) (hj : j1 = j2) (hv : v1 = v2) :
    sortShiftCore b1 k1 sh lim mem hsz1 hf1 j1 v1 hp1 hl1 =
      sortShiftCore b2 k2 sh lim mem hsz2 hf2 j2 v2 hp2 hl2 := by
  subst hb hk hj hv; rfl

private theorem sortShiftCore_steps {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : SortShiftDesc} (hc : SortShiftContract P fn liveIn desc) (lim : UInt64) :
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
        LocalSteps P pc hi mem pcE hiE r.2 ∧ hiE.size = hi.size ∧
        getSlotD hiE desc.sJ = r.1 ∧
        (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ desc.sJ →
          (liveIn.getD desc.exitOff #[]).getD u.toNat false = true →
          getSlotD hiE u = getSlotD hi u) := by
  intro fuel; induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ hjPos _ hfuel
    exact absurd (Nat.lt_of_lt_of_le hjPos hfuel) (Nat.not_lt_zero _)
  | succ m ih =>
    intro pc hi mem hsz hhi hns hpc hfit hjPos hjLt hfuel
    have hstep := hc.2.2.2.2.2.2 pc hi mem lim hsz hhi hns hpc hfit hjPos hjLt
    unfold sortShiftCore
    by_cases hz : (getSlotD hi desc.sJ - 1 == 0) = true
    · rw [dite_eq_left hz] at hstep ⊢; exact hstep
    · rw [dite_eq_right hz] at hstep ⊢
      have hj1Pos := ss_u64_pos_of_ne0 hz
      have hj1Lt := ss_u64_sub1_lt hjPos hjLt
      have hjm1Lt := ss_u64_sub1_lt hj1Pos hj1Lt
      let mem1 := st8 mem (getSlotD hi desc.sBase + (getSlotD hi desc.sJ <<< 3)).toUSize
        (getSlotD hi desc.sVal) (sortShift_addr_ok hsz hfit hjLt) hsz
      have hmem1Sz : mem1.size = mem.size := ss_st8_size
      have hszM1 := hmem1Sz.symm ▸ hsz; have hfitM1 := hmem1Sz.symm ▸ hfit
      let v := ld8 mem1 (getSlotD hi desc.sBase + ((getSlotD hi desc.sJ - 1 - 1) <<< 3)).toUSize
        (sortShift_addr_ok hszM1 hfitM1 hjm1Lt) hszM1
      by_cases hlt : getSlotD hi desc.sKey < v >>> desc.sh.toUInt64
      · rw [ite_eq_left hlt] at hstep ⊢
        obtain ⟨pcN, hiN, hpcN, hstepsN, hszN, hJN, hBN, hVN, hKN, hPresN⟩ := hstep
        have hj1Le : (getSlotD hi desc.sJ - 1).toNat ≤ m :=
          (ss_u64_sub1_toNat hjPos).symm ▸ Nat.sub_le_of_le_add (Nat.add_comm 1 m ▸ hfuel)
        have hrec := ih pcN hiN mem1 hszM1 (hszN.symm ▸ hhi) (hszN.symm ▸ hns) hpcN
          (hBN.symm ▸ hfitM1) (hJN.symm ▸ hj1Pos) (hJN.symm ▸ hj1Lt) (hJN.symm ▸ hj1Le)
        rw [sortShiftCore_congr (hsz2 := hszM1) (hf2 := hfitM1) (hp2 := hj1Pos) (hl2 := hj1Lt)
          hBN hKN hJN hVN] at hrec
        obtain ⟨pcE, hiE, hpcE, hstepsE, hszE, hJE, hPresE⟩ := hrec
        exact ⟨pcE, hiE, hpcE, hstepsN.trans hstepsE, hszE.trans hszN, hJE,
          fun u huLt huJ hlv => (hPresE u huLt huJ hlv).trans (hPresN u huLt huJ hlv)⟩
      · rw [ite_eq_right hlt] at hstep ⊢; exact hstep

/-! ## Binary Max-Heap Sift-Up Soundness (`checkHeapSiftUpAt_sound`) -/

/-- Extracted single-iteration contract for a validated `HeapSiftUpDesc`. -/
private def HeapSiftUpContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (d : HeapSiftUpDesc) : Prop :=
  (liveIn.getD d.exitOff #[]).size = fn.numSlots.toNat ∧
  (∀ (pc : USize) (hi mem : ByteArray) (hpLim : UInt64)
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
      let p := getSlotD hi d.sP; let pp := getSlotD hi d.sPp; let pv := getSlotD hi d.sPv
      let hp := getSlotD hi d.sHp; let ps := getSlotD hi d.sPs; let sc := getSlotD hi d.sSc
      let nvars := getSlotD hi d.sNvars; let vsc := getSlotD hi d.sVsc
      let psc := ld8 mem (sc + (pv <<< 3)).toUSize (sortShift_addr_ok hsz hScFit hpvLt) hsz
      if vsc ≤ psc then
        ∃ pcE hiE, pcE.toNat = fn.entry.toNat + d.exitOff ∧
          LocalSteps P pc hi mem pcE hiE mem ∧ hiE.size = hi.size ∧
          getSlotD hiE d.sPp = p ∧
          (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ d.sPp →
            (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
            getSlotD hiE u = getSlotD hi u)
      else
        let mem1 := st4 mem (hp + (p <<< 2)).toUSize pv
          (heapSiftUp_addr4_ok hsz hHpFit hpLt) hsz
        have hmem1Sz : mem1.size = mem.size := ss_st4_size
        let mem2 := st4 mem1 (ps + (pv <<< 2)).toUSize p
          (heapSiftUp_addr4_ok (hmem1Sz ▸ hsz) (hmem1Sz ▸ hPsFit) hpvLt) (hmem1Sz ▸ hsz)
        if hz : pp == 0 then
          ∃ pcE hiE, pcE.toNat = fn.entry.toNat + d.exitOff ∧
            LocalSteps P pc hi mem pcE hiE mem2 ∧ hiE.size = hi.size ∧
            getSlotD hiE d.sPp = 0 ∧
            (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ d.sPp →
              (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
              getSlotD hiE u = getSlotD hi u)
        else
          have hmem2Sz : mem2.size = mem.size := ss_st4_size.trans hmem1Sz
          have hppPos : 0 < pp.toNat := ss_u64_pos_of_ne0 hz
          let pp' := (pp - 1) >>> 1
          have hpp'LtLim : pp'.toNat < hpLim.toNat :=
            Nat.lt_trans (ss_shr1_sub1_lt hppPos) hppLt
          let pv' := ld4 mem2 (hp + (pp' <<< 2)).toUSize
            (heapSiftUp_addr4_ok (hmem2Sz ▸ hsz) (hmem2Sz ▸ hHpFit) hpp'LtLim) (hmem2Sz ▸ hsz)
          if nvars ≤ pv' then
            ∃ pcE hiE, pcE.toNat = fn.entry.toNat + d.exitOff ∧
              LocalSteps P pc hi mem pcE hiE mem2 ∧ hiE.size = hi.size ∧
              getSlotD hiE d.sPp = pp ∧
              (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ d.sPp →
                (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
                getSlotD hiE u = getSlotD hi u)
          else
            ∃ pcN hiN, pcN.toNat = fn.entry.toNat + d.headerOff ∧
              LocalSteps P pc hi mem pcN hiN mem2 ∧ hiN.size = hi.size ∧
              getSlotD hiN d.sP = pp ∧ getSlotD hiN d.sPp = pp' ∧ getSlotD hiN d.sPv = pv' ∧
              getSlotD hiN d.sHp = hp ∧ getSlotD hiN d.sPs = ps ∧ getSlotD hiN d.sSc = sc ∧
              getSlotD hiN d.sNvars = nvars ∧ getSlotD hiN d.sVsc = vsc ∧
              (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ d.sPp →
                (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
                getSlotD hiN u = getSlotD hi u))

private theorem checkHeapSiftUpAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : HeapSiftUpDesc}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hchk : checkHeapSiftUpAt fn slice liveIn st = some d) :
    HeapSiftUpContract P fn liveIn d := by
  refine checkHeapSiftUpAt_unpack hchk fun sP2 sPp4 sPv0 sHp2 sPs3 sSc0 sNvars8 sVsc1
      tSc0 tSub5 tNext6 subMask restorePc exitPc backPc hst11 heRest heExit
      hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hsRest hcond hdEq => ?_
  rw [hdEq]
  refine ba6 hcond fun hPcs hMaskB hBds hRoD hCoreD hDead =>
    ba5 hPcs fun hBackPcB _ hExLtB hRestFall hExSzB =>
    all11 hBds fun hPLtB hPpLtB hPvLtB hHpLtB hPsLtB hScLtB hNvLtB hVscLtB htScB htSubB htNextB =>
    all6 hRoD fun hPRo hPpRo hPvRo htScRo htSubRo htNextRo =>
    all5 hPRo fun hPHpB hPPsB hPScB hPNvB hPVscB =>
    all5 hPpRo fun hPpHpB hPpPsB hPpScB hPpNvB hPpVscB =>
    all5 hPvRo fun hPvHpB hPvPsB hPvScB hPvNvB hPvVscB =>
    all5 htScRo fun htScHpB htScPsB htScScB htScNvB htScVscB =>
    all5 htSubRo fun htSubHpB htSubPsB htSubScB htSubNvB htSubVscB =>
    all5 htNextRo fun htNextHpB htNextPsB htNextScB htNextNvB htNextVscB =>
    ba10 hCoreD fun hPPpB hPPvB hPpPvB htScPB htScPpB htScPvB
        htSubPpB htNextPB htNextPpB htNextPvB =>
    all5 hDead fun hDPB hDPvB hDtScB hDtSubB hDtNextB => ?_
  have hBackPc := beq_iff_eq.mp hBackPcB; have hExSz := beq_iff_eq.mp hExSzB
  have hExLt := of_decide_eq_true hExLtB
  have hMask : subMask = 0xffffffff ∨ subMask = 0xffffffffffffffff :=
    ((Bool.or_eq_true _ _).mp hMaskB).imp beq_iff_eq.mp beq_iff_eq.mp
  have hPLt := of_decide_eq_true hPLtB; have hPpLt := of_decide_eq_true hPpLtB
  have hPvLt := of_decide_eq_true hPvLtB; have hHpLt := of_decide_eq_true hHpLtB
  have hPsLt := of_decide_eq_true hPsLtB; have hScLt := of_decide_eq_true hScLtB
  have hNvLt := of_decide_eq_true hNvLtB; have hVscLt := of_decide_eq_true hVscLtB
  have htScLt := of_decide_eq_true htScB; have htSubLt := of_decide_eq_true htSubB
  have htNextLt := of_decide_eq_true htNextB
  have hPHp := bne_iff_ne.mp hPHpB; have hPPs := bne_iff_ne.mp hPPsB
  have hPSc := bne_iff_ne.mp hPScB; have hPNv := bne_iff_ne.mp hPNvB
  have hPVsc := bne_iff_ne.mp hPVscB; have hPpHp := bne_iff_ne.mp hPpHpB
  have hPpPs := bne_iff_ne.mp hPpPsB; have hPpSc := bne_iff_ne.mp hPpScB
  have hPpNv := bne_iff_ne.mp hPpNvB; have hPpVsc := bne_iff_ne.mp hPpVscB
  have hPvHp := bne_iff_ne.mp hPvHpB; have hPvPs := bne_iff_ne.mp hPvPsB
  have hPvSc := bne_iff_ne.mp hPvScB; have hPvNv := bne_iff_ne.mp hPvNvB
  have hPvVsc := bne_iff_ne.mp hPvVscB; have htScHp := bne_iff_ne.mp htScHpB
  have htScPs := bne_iff_ne.mp htScPsB; have htScSc := bne_iff_ne.mp htScScB
  have htScNv := bne_iff_ne.mp htScNvB; have htScVsc := bne_iff_ne.mp htScVscB
  have htSubHp := bne_iff_ne.mp htSubHpB; have htSubPs := bne_iff_ne.mp htSubPsB
  have htSubSc := bne_iff_ne.mp htSubScB; have htSubNv := bne_iff_ne.mp htSubNvB
  have htSubVsc := bne_iff_ne.mp htSubVscB; have htNextHp := bne_iff_ne.mp htNextHpB
  have htNextPs := bne_iff_ne.mp htNextPsB; have htNextSc := bne_iff_ne.mp htNextScB
  have htNextNv := bne_iff_ne.mp htNextNvB; have htNextVsc := bne_iff_ne.mp htNextVscB
  have hPPp := bne_iff_ne.mp hPPpB; have hPPv := bne_iff_ne.mp hPPvB
  have hPpPv := bne_iff_ne.mp hPpPvB; have htScP := bne_iff_ne.mp htScPB
  have htScPp := bne_iff_ne.mp htScPpB; have htScPv := bne_iff_ne.mp htScPvB
  have htSubPp := bne_iff_ne.mp htSubPpB; have htNextP := bne_iff_ne.mp htNextPB
  have htNextPp := bne_iff_ne.mp htNextPpB; have htNextPv := bne_iff_ne.mp htNextPvB
  have hDP := ss_not_eq_false hDPB; have hDPv := ss_not_eq_false hDPvB
  have hDtSc := ss_not_eq_false hDtScB; have hDtSub := ss_not_eq_false hDtSubB
  have hDtNext := ss_not_eq_false hDtNextB
  refine ⟨hExSz, ?_⟩
  intro pc hi mem hpLim hsz hhi hns hpc hHpFit hPsFit hScFit hpLt hppLt hpp32 hpvLt
  let p := getSlotD hi sP2; let pp := getSlotD hi sPp4; let pv := getSlotD hi sPv0
  let hp := getSlotD hi sHp2; let ps := getSlotD hi sPs3; let sc := getSlotD hi sSc0
  let nvars := getSlotD hi sNvars8; let vsc := getSlotD hi sVsc1
  have hsh1 : (1 : UInt8).toUInt64 = 1 := rfl
  -- Step 0: ld8x tSc0, sSc0, sPv0, 0, ~0
  have hfit0 := sortShift_addr_ok hsz hScFit hpvLt
  obtain ⟨pc1, hi1, st0, hpc1, hsz1, hg1⟩ := step_ld8x0 hwf hcode hs0 hpc
    (ss_lt_add hst11 (by decide)) hsz hhi (slotOk_of_lt hns htScLt)
    (slotOk_of_lt hns hScLt) (slotOk_of_lt hns hPvLt) hfit0
  let psc := ld8 mem (sc + (pv <<< 3)).toUSize hfit0 hsz
  have hns1 := hsz1.symm ▸ hns; have hhi1 := hsz1.symm ▸ hhi
  have hVsc1 := get_ne hg1 htScVsc.symm; have hP1 := get_ne hg1 htScP.symm
  have hPres1 : ∀ u : Slot,
      (liveIn.getD (exitPc.toNat - fn.entry.toNat) #[]).getD u.toNat false = true →
      getSlotD hi1 u = getSlotD hi u :=
    pres_of_dead hg1 hDtSc fun _ _ => rfl
  -- Step 1: juge tSc0, sVsc1, restorePc
  have hbr1 := step_juge_br hwf hcode hs1 hpc1 (ss_lt_add1 hst11 (by decide)) hsz hhi1
    (slotOk_of_lt hns1 htScLt) (slotOk_of_lt hns1 hVscLt)
  by_cases hgeSc : vsc ≤ psc
  · rw [ite_eq_left hgeSc]
    obtain ⟨st1, hpc2⟩ := hbr1.1 (by rw [hVsc1, get_eq hg1]; exact hgeSc)
    have hpcR := hpc2.trans (Nat.add_sub_of_le heRest).symm
    have hRest1Lt : restorePc.toNat - fn.entry.toNat + 1 < slice.size := by
      rcases heapRestoreFallOk_spec hRestFall with hEq | hj
      · exact hEq.symm ▸ hExLt
      · exact (Array.getElem?_eq_some_iff.mp hj).1
    obtain ⟨pcR1, hiR, stR, hpcR1, hszR, hgR⟩ := step_mov hwf hcode hsRest hpcR hRest1Lt
      hsz hhi1 (slotOk_of_lt hns1 hPpLt) (slotOk_of_lt hns1 hPLt)
    have hszR' := hszR.trans hsz1; have hhiR := hszR'.symm ▸ hhi
    have hPpR : getSlotD hiR sPp4 = p := (get_eq hgR).trans hP1
    have hPresR : ∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ sPp4 →
        (liveIn.getD (exitPc.toNat - fn.entry.toNat) #[]).getD u.toNat false = true →
        getSlotD hiR u = getSlotD hi u := fun u _ huPp hlv =>
      (get_ne hgR huPp).trans (hPres1 u hlv)
    rcases heapRestoreFallOk_spec hRestFall with hEq | hj
    · exact ⟨pcR1, hiR, hpcR1.trans (congrArg (fn.entry.toNat + ·) hEq.symm),
        (st0.trans st1).trans stR, hszR', hPpR, hPresR⟩
    · obtain ⟨stJ, hpcJ⟩ := step_jmp hcode hj hpcR1 hsz hhiR
      exact ⟨exitPc.toUSize, hiR, hpcJ.trans (Nat.add_sub_of_le heExit).symm,
        ((st0.trans st1).trans stR).trans stJ, hszR', hPpR, hPresR⟩
  · rw [ite_eq_right hgeSc]
    obtain ⟨pc2, st1, hpc2⟩ := hbr1.2 (by rw [hVsc1, get_eq hg1]; exact hgeSc)
    have h01 := st0.trans st1
    have hPv1 := get_ne hg1 htScPv.symm; have hHp1 := get_ne hg1 htScHp.symm
    have hPs1 := get_ne hg1 htScPs.symm; have hPp1 := get_ne hg1 htScPp.symm
    -- Step 2: st4x sPv0, sHp2, sP2, 0
    have hfit2 := heapSiftUp_addr4_ok hsz hHpFit hpLt
    obtain ⟨pc3, st2, hpc3⟩ := step_st4x0 hwf hcode hs2 hpc2 (ss_lt_add1 hst11 (by decide))
      hsz hhi1 (slotOk_of_lt hns1 hPvLt) (slotOk_of_lt hns1 hHpLt)
      (slotOk_of_lt hns1 hPLt) hPv1 hHp1 hP1 hfit2
    let mem1 := st4 mem (hp + (p <<< 2)).toUSize pv hfit2 hsz
    have hmem1Sz : mem1.size = mem.size := ss_st4_size
    have hszM1 := hmem1Sz.symm ▸ hsz
    -- Step 3: st4x sP2, sPs3, sPv0, 0
    have hfit3 := heapSiftUp_addr4_ok hszM1 (hmem1Sz.symm ▸ hPsFit) hpvLt
    obtain ⟨pc4, st3, hpc4⟩ := step_st4x0 hwf hcode hs3 hpc3 (ss_lt_add1 hst11 (by decide))
      hszM1 hhi1 (slotOk_of_lt hns1 hPLt) (slotOk_of_lt hns1 hPsLt)
      (slotOk_of_lt hns1 hPvLt) hP1 hPs1 hPv1 hfit3
    let mem2 := st4 mem1 (ps + (pv <<< 2)).toUSize p hfit3 hszM1
    have hmem2Sz : mem2.size = mem.size := ss_st4_size.trans hmem1Sz
    have hszM2 := hmem2Sz.symm ▸ hsz
    have h03 := (h01.trans st2).trans st3
    -- Step 4: jeqI sPp4, 0, exitPc
    by_cases hz : (pp == 0) = true
    · rw [dite_eq_left hz]
      obtain ⟨st4s, hpc5⟩ := step_jeqI0_t hwf hcode hs4 hpc4 (ss_lt_add1 hst11 (by decide))
        hszM2 hhi1 (slotOk_of_lt hns1 hPpLt) (hPp1.symm ▸ hz)
      exact ⟨exitPc.toUSize, hi1, hpc5.trans (Nat.add_sub_of_le heExit).symm,
        h03.trans st4s, hsz1, hPp1.trans (beq_iff_eq.mp hz), fun u _ _ hlv => hPres1 u hlv⟩
    · rw [dite_eq_right hz]
      obtain ⟨pc5, st4s, hpc5⟩ := step_jeqI0_f hwf hcode hs4 hpc4 (ss_lt_add1 hst11 (by decide))
        hszM2 hhi1 (slotOk_of_lt hns1 hPpLt) (hPp1.symm ▸ hz)
      have h04 := h03.trans st4s
      have hppPos := ss_u64_pos_of_ne0 hz
      have hSubMaskEq : (pp - 1) &&& subMask = pp - 1 := by
        rcases hMask with rfl | rfl
        · exact ss_and_u32_of_lt ((ss_u64_sub1_toNat hppPos).symm ▸
            Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (Nat.lt_succ_of_le hpp32))
        · exact ss_and_all1 (pp - 1)
      -- Step 5: subI tSub5, sPp4, 1, subMask
      obtain ⟨pc6, hi5, st5, hpc6, hsz5, hg5⟩ := step_subI1_mask hwf hcode hs5 hpc5
        (ss_lt_add1 hst11 (by decide)) hszM2 hhi1 (slotOk_of_lt hns1 htSubLt)
        (slotOk_of_lt hns1 hPpLt)
      have hsz5' := hsz5.trans hsz1; have hns5 := hsz5'.symm ▸ hns; have hhi5 := hsz5'.symm ▸ hhi
      have hSub5 : getSlotD hi5 tSub5 = pp - 1 := by rw [get_eq hg5, hPp1, hSubMaskEq]
      -- Step 6: lshrI tNext6, tSub5, 1
      obtain ⟨pc7, hi6, st6, hpc7, hsz6, hg6⟩ := step_lshrI hwf hcode hs6 hpc6
        (ss_lt_add1 hst11 (by decide)) hszM2 hhi5 (slotOk_of_lt hns5 htNextLt)
        (slotOk_of_lt hns5 htSubLt)
      have hsz6' := hsz6.trans hsz5'; have hns6 := hsz6'.symm ▸ hns; have hhi6 := hsz6'.symm ▸ hhi
      let pp' := (pp - 1) >>> 1
      have hNext6 : getSlotD hi6 tNext6 = pp' := by rw [get_eq hg6, hSub5, hsh1]
      have hHp6 : getSlotD hi6 sHp2 = hp := by
        rw [get_ne hg6 htNextHp.symm, get_ne hg5 htSubHp.symm, hHp1]
      -- Step 7: ld4x sPv0, sHp2, tNext6, 0, 0xffffffff
      have hpp'LtLim := Nat.lt_trans (ss_shr1_sub1_lt hppPos) hppLt
      have hfit7 := heapSiftUp_addr4_ok hszM2 (hmem2Sz.symm ▸ hHpFit) hpp'LtLim
      obtain ⟨pc8, hi7, st7, hpc8, hsz7, hg7⟩ := step_ld4x0 hwf hcode hs7 hpc7
        (ss_lt_add1 hst11 (by decide)) hszM2 hhi6 (slotOk_of_lt hns6 hPvLt)
        (slotOk_of_lt hns6 hHpLt) (slotOk_of_lt hns6 htNextLt) hHp6 hNext6 hfit7
      have hsz7' := hsz7.trans hsz6'; have hns7 := hsz7'.symm ▸ hns; have hhi7 := hsz7'.symm ▸ hhi
      let pv' := ld4 mem2 (hp + (pp' <<< 2)).toUSize hfit7 hszM2
      have hNv7 : getSlotD hi7 sNvars8 = nvars := by
        rw [get_ne hg7 hPvNv.symm, get_ne hg6 htNextNv.symm,
          get_ne hg5 htSubNv.symm, get_ne hg1 htScNv.symm]
      have hPp7 : getSlotD hi7 sPp4 = pp := by
        rw [get_ne hg7 hPpPv, get_ne hg6 htNextPp.symm, get_ne hg5 htSubPp.symm, hPp1]
      have hPres7 := pres_of_dead hg7 hDPv <| pres_of_dead hg6 hDtNext <|
        pres_of_dead hg5 hDtSub hPres1
      have h07 := ((h04.trans st5).trans st6).trans st7
      -- Step 8: juge sPv0, sNvars8, exitPc
      have hbr8 := step_juge_br hwf hcode hs8 hpc8 (ss_lt_add1 hst11 (by decide)) hszM2 hhi7
        (slotOk_of_lt hns7 hPvLt) (slotOk_of_lt hns7 hNvLt)
      by_cases hgeNv : nvars ≤ pv'
      · rw [ite_eq_left hgeNv]
        obtain ⟨st8s, hpc9⟩ := hbr8.1 (by rw [hNv7, get_eq hg7]; exact hgeNv)
        exact ⟨exitPc.toUSize, hi7, hpc9.trans (Nat.add_sub_of_le heExit).symm,
          h07.trans st8s, hsz7', hPp7, fun u _ _ hlv => hPres7 u hlv⟩
      · rw [ite_eq_right hgeNv]
        obtain ⟨pc9, st8s, hpc9⟩ := hbr8.2 (by rw [hNv7, get_eq hg7]; exact hgeNv)
        -- Step 9: mov sP2, sPp4
        obtain ⟨pc10, hi9, st9, hpc10, hsz9, hg9⟩ := step_mov hwf hcode hs9 hpc9
          (ss_lt_add1 hst11 (by decide)) hszM2 hhi7 (slotOk_of_lt hns7 hPLt)
          (slotOk_of_lt hns7 hPpLt)
        have hsz9' := hsz9.trans hsz7'; have hns9 := hsz9'.symm ▸ hns; have hhi9 := hsz9'.symm ▸ hhi
        -- Step 10: mov sPp4, tNext6
        obtain ⟨pc11, hi10, st10, hpc11, hsz10, hg10⟩ := step_mov hwf hcode hs10 hpc10
          (ss_lt_add1 hst11 (by decide)) hszM2 hhi9 (slotOk_of_lt hns9 hPpLt)
          (slotOk_of_lt hns9 htNextLt)
        have hsz10' := hsz10.trans hsz9'; have hhi10 := hsz10'.symm ▸ hhi
        -- Step 11: jmp backPc
        obtain ⟨st11, hpc12⟩ := step_jmp hcode hs11 hpc11 hszM2 hhi10
        have hNext9 : getSlotD hi9 tNext6 = pp' := by
          rw [get_ne hg9 htNextP, get_ne hg7 htNextPv, hNext6]
        exact ⟨backPc.toUSize, hi10, hpc12.trans hBackPc,
          (((h07.trans st8s).trans st9).trans st10).trans st11, hsz10',
          by rw [get_ne hg10 hPPp, get_eq hg9, hPp7],
          by rw [get_eq hg10, hNext9],
          by rw [get_ne hg10 hPpPv.symm, get_ne hg9 hPPv.symm, get_eq hg7],
          by rw [get_ne hg10 hPpHp.symm, get_ne hg9 hPHp.symm, get_ne hg7 hPvHp.symm, hHp6],
          by rw [get_ne hg10 hPpPs.symm, get_ne hg9 hPPs.symm, get_ne hg7 hPvPs.symm,
                 get_ne hg6 htNextPs.symm, get_ne hg5 htSubPs.symm, hPs1],
          by rw [get_ne hg10 hPpSc.symm, get_ne hg9 hPSc.symm, get_ne hg7 hPvSc.symm,
                 get_ne hg6 htNextSc.symm, get_ne hg5 htSubSc.symm, get_ne hg1 htScSc.symm],
          by rw [get_ne hg10 hPpNv.symm, get_ne hg9 hPNv.symm, hNv7],
          by rw [get_ne hg10 hPpVsc.symm, get_ne hg9 hPVsc.symm, get_ne hg7 hPvVsc.symm,
                 get_ne hg6 htNextVsc.symm, get_ne hg5 htSubVsc.symm, hVsc1],
          fun u _ huPp hlv =>
            (get_ne hg10 huPp).trans (pres_of_dead hg9 hDP hPres7 u hlv)⟩

private theorem heapSiftUpCore_congr
    {hp1 hp2 ps1 ps2 sc1 sc2 nv1 nv2 vsc1 vsc2 hpLim p1 p2 pp1 pp2 pv1 pv2 : UInt64}
    {mem : ByteArray} {hsz1 hsz2 : mem.size < USize.size}
    {hH1 : hp1.toNat + hpLim.toNat * 4 ≤ mem.size} {hH2 : hp2.toNat + hpLim.toNat * 4 ≤ mem.size}
    {hP1 : ps1.toNat + nv1.toNat * 4 ≤ mem.size} {hP2 : ps2.toNat + nv2.toNat * 4 ≤ mem.size}
    {hS1 : sc1.toNat + nv1.toNat * 8 ≤ mem.size} {hS2 : sc2.toNat + nv2.toNat * 8 ≤ mem.size}
    {hpL1 : p1.toNat < hpLim.toNat} {hpL2 : p2.toNat < hpLim.toNat}
    {hppL1 : pp1.toNat < hpLim.toNat} {hppL2 : pp2.toNat < hpLim.toNat}
    {h32_1 : pp1.toNat ≤ 0xffffffff} {h32_2 : pp2.toNat ≤ 0xffffffff}
    {hpv1 : pv1.toNat < nv1.toNat} {hpv2 : pv2.toNat < nv2.toNat}
    (hhp : hp1 = hp2) (hps : ps1 = ps2) (hsc : sc1 = sc2) (hnv : nv1 = nv2) (hvsc : vsc1 = vsc2)
    (hp : p1 = p2) (hpp : pp1 = pp2) (hpv : pv1 = pv2) :
    heapSiftUpCore hp1 ps1 sc1 nv1 vsc1 hpLim mem hsz1 hH1 hP1 hS1 p1 pp1 pv1
        hpL1 hppL1 h32_1 hpv1 =
      heapSiftUpCore hp2 ps2 sc2 nv2 vsc2 hpLim mem hsz2 hH2 hP2 hS2 p2 pp2 pv2
        hpL2 hppL2 h32_2 hpv2 := by
  subst hhp hps hsc hnv hvsc hp hpp hpv; rfl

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
      let r := heapSiftUpCore (getSlotD hi d.sHp) (getSlotD hi d.sPs) (getSlotD hi d.sSc)
        (getSlotD hi d.sNvars) (getSlotD hi d.sVsc) hpLim mem
        hsz hHpFit hPsFit hScFit (getSlotD hi d.sP) (getSlotD hi d.sPp) (getSlotD hi d.sPv)
        hpLt hppLt hpp32 hpvLt
      ∃ pcE hiE, pcE.toNat = fn.entry.toNat + d.exitOff ∧
        LocalSteps P pc hi mem pcE hiE r.2 ∧ hiE.size = hi.size ∧
        getSlotD hiE d.sPp = r.1 ∧
        (∀ u : Slot, u.toNat < fn.numSlots.toNat → u ≠ d.sPp →
          (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
          getSlotD hiE u = getSlotD hi u) := by
  intro fuel; induction fuel with
  | zero =>
    intro pc hi mem hsz hhi hns hpc hHpFit hPsFit hScFit hpLt hppLt hpp32 hpvLt hfuel
    have hppBeq : (getSlotD hi d.sPp == 0) = true :=
      beq_iff_eq.mpr (UInt64.toNat.inj (Nat.eq_zero_of_le_zero hfuel))
    have hstep :=
      hc.2 pc hi mem hpLim hsz hhi hns hpc hHpFit hPsFit hScFit hpLt hppLt hpp32 hpvLt
    unfold heapSiftUpCore
    by_cases hgeSc : getSlotD hi d.sVsc ≤ ld8 mem
        (getSlotD hi d.sSc + (getSlotD hi d.sPv <<< 3)).toUSize
        (sortShift_addr_ok hsz hScFit hpvLt) hsz
    · rw [ite_eq_left hgeSc] at hstep ⊢; exact hstep
    · rw [ite_eq_right hgeSc] at hstep ⊢
      rw [dite_eq_left hppBeq] at hstep ⊢; exact hstep
  | succ m ih =>
    intro pc hi mem hsz hhi hns hpc hHpFit hPsFit hScFit hpLt hppLt hpp32 hpvLt hfuel
    have hstep :=
      hc.2 pc hi mem hpLim hsz hhi hns hpc hHpFit hPsFit hScFit hpLt hppLt hpp32 hpvLt
    unfold heapSiftUpCore
    by_cases hgeSc : getSlotD hi d.sVsc ≤ ld8 mem
        (getSlotD hi d.sSc + (getSlotD hi d.sPv <<< 3)).toUSize
        (sortShift_addr_ok hsz hScFit hpvLt) hsz
    · rw [ite_eq_left hgeSc] at hstep ⊢; exact hstep
    · rw [ite_eq_right hgeSc] at hstep ⊢
      by_cases hz : (getSlotD hi d.sPp == 0) = true
      · rw [dite_eq_left hz] at hstep ⊢; exact hstep
      · rw [dite_eq_right hz] at hstep ⊢
        have hppPos := ss_u64_pos_of_ne0 hz
        have hpp'LtPp := ss_shr1_sub1_lt hppPos
        have hpp'LtLim := Nat.lt_trans hpp'LtPp hppLt
        let mem1 := st4 mem (getSlotD hi d.sHp + (getSlotD hi d.sP <<< 2)).toUSize
          (getSlotD hi d.sPv) (heapSiftUp_addr4_ok hsz hHpFit hpLt) hsz
        have hmem1Sz : mem1.size = mem.size := ss_st4_size
        let mem2 := st4 mem1 (getSlotD hi d.sPs + (getSlotD hi d.sPv <<< 2)).toUSize
          (getSlotD hi d.sP)
          (heapSiftUp_addr4_ok (hmem1Sz.symm ▸ hsz) (hmem1Sz.symm ▸ hPsFit) hpvLt)
          (hmem1Sz.symm ▸ hsz)
        have hmem2Sz : mem2.size = mem.size := ss_st4_size.trans hmem1Sz
        have hszM2 := hmem2Sz.symm ▸ hsz
        have hHpFitM2 := hmem2Sz.symm ▸ hHpFit
        have hPsFitM2 := hmem2Sz.symm ▸ hPsFit
        have hScFitM2 := hmem2Sz.symm ▸ hScFit
        let pv' := ld4 mem2 (getSlotD hi d.sHp + (((getSlotD hi d.sPp - 1) >>> 1) <<< 2)).toUSize
          (heapSiftUp_addr4_ok hszM2 hHpFitM2 hpp'LtLim) hszM2
        by_cases hgeNv : getSlotD hi d.sNvars ≤ pv'
        · rw [ite_eq_left hgeNv] at hstep; rw [dite_eq_left hgeNv]; exact hstep
        · rw [ite_eq_right hgeNv] at hstep; rw [dite_eq_right hgeNv]
          obtain ⟨pcN, hiN, hpcN, hstepsN, hszN,
            hPN, hPpN, hPvN, hHpN, hPsN, hScN, hNvN, hVscN, hPresN⟩ := hstep
          have hpv'Lt : pv'.toNat < (getSlotD hi d.sNvars).toNat :=
            Nat.lt_of_not_ge fun h => hgeNv (UInt64.le_iff_toNat_le.mpr h)
          have hpp'32 : ((getSlotD hi d.sPp - 1) >>> 1).toNat ≤ 0xffffffff :=
            Nat.le_trans (Nat.le_of_lt hpp'LtPp) hpp32
          have hpp'LeM : ((getSlotD hi d.sPp - 1) >>> 1).toNat ≤ m :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hpp'LtPp hfuel)
          have hPsFitN :
              (getSlotD hiN d.sPs).toNat + (getSlotD hiN d.sNvars).toNat * 4 ≤ mem2.size := by
            rw [hPsN, hNvN]; exact hPsFitM2
          have hScFitN :
              (getSlotD hiN d.sSc).toNat + (getSlotD hiN d.sNvars).toNat * 8 ≤ mem2.size := by
            rw [hScN, hNvN]; exact hScFitM2
          have hrec := ih pcN hiN mem2 hszM2 (hszN.symm ▸ hhi) (hszN.symm ▸ hns) hpcN
            (hHpN.symm ▸ hHpFitM2) hPsFitN hScFitN (hPN.symm ▸ hppLt) (hPpN.symm ▸ hpp'LtLim)
            (hPpN.symm ▸ hpp'32) (by rw [hPvN, hNvN]; exact hpv'Lt) (hPpN.symm ▸ hpp'LeM)
          rw [heapSiftUpCore_congr (hsz2 := hszM2) (hH2 := hHpFitM2) (hP2 := hPsFitM2)
            (hS2 := hScFitM2) (hpL2 := hppLt) (hppL2 := hpp'LtLim) (h32_2 := hpp'32)
            (hpv2 := hpv'Lt) hHpN hPsN hScN hNvN hVscN hPN hPpN hPvN] at hrec
          obtain ⟨pcE, hiE, hpcE, hstepsE, hszE, hPpE, hPresE⟩ := hrec
          exact ⟨pcE, hiE, hpcE, hstepsN.trans hstepsE, hszE.trans hszN, hPpE,
            fun u huLt huPp hlv => (hPresE u huLt huPp hlv).trans (hPresN u huLt huPp hlv)⟩

private theorem ss_frameLiveAgree_of_set {ns : UInt16} {row : Array Bool}
    {hi hiE : ByteArray} {sW : Slot} {v : UInt64} {hhi : hi.size < USize.size}
    (hok : Frame.SlotOk hi sW) (hns : ns.toNat * 8 ≤ hi.size)
    (hrow : row.size = ns.toNat) (hszE : hiE.size = hi.size)
    (hv : getSlotD hiE sW = v)
    (hpres : ∀ u : Slot, u.toNat < ns.toNat → u ≠ sW →
      row.getD u.toNat false = true → getSlotD hiE u = getSlotD hi u) :
    FrameLiveAgree ns row hiE (Frame.set hi sW v hok hhi) := by
  have hszS := Frame.set_size hi sW v hok hhi
  refine ⟨hrow, hszE.symm ▸ hns, hszE.symm ▸ hhi, hszS.symm ▸ hns, hszS.symm ▸ hhi, ?_⟩
  intro s hsLt hlv hA hB hszA hszB
  rw [← getSlotD_eq hA hszA, ← getSlotD_eq hB hszB]
  by_cases heq : s = sW
  · subst heq; rw [getSlotD_set_same hok hhi, hv]
  · rw [getSlotD_set_ne hok hhi heq, hpres s hsLt heq hlv]

private theorem checkHeapSiftUpAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : HeapSiftUpDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hchk : checkHeapSiftUpAt fn slice liveIn st = some d)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execHeapSiftUpHi d hi mem hhi = .ok () hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + d.exitOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD d.exitOff #[]) hiEnd hi' := by
  have hc := checkHeapSiftUpAt_contract hwf hcode hchk
  unfold execHeapSiftUpHi at hexec
  obtain ⟨hsU, hexec⟩ := dite_ok_elim hexec
  have hs := heapSlotsByteOkU_props hhi hsU
  obtain ⟨hok, hexec⟩ := dite_ok_elim hexec
  have hp := heapSiftUpBounds_props hok
  have hEqP := getSlotD_eq hs.1 hhi; have hEqPp := getSlotD_eq hs.2.1 hhi
  have hEqPv := getSlotD_eq hs.2.2.1 hhi; have hEqHp := getSlotD_eq hs.2.2.2.1 hhi
  have hEqPs := getSlotD_eq hs.2.2.2.2.1 hhi; have hEqSc := getSlotD_eq hs.2.2.2.2.2.1 hhi
  have hEqNv := getSlotD_eq hs.2.2.2.2.2.2.1 hhi; have hEqVsc := getSlotD_eq hs.2.2.2.2.2.2.2 hhi
  let hpLim := heapLimU64 (Frame.get hi d.sP hs.1 hhi) (Frame.get hi d.sPp hs.2.1 hhi)
  have hPsFit : (getSlotD hi d.sPs).toNat + (getSlotD hi d.sNvars).toNat * 4 ≤ mem.size := by
    rw [hEqPs, hEqNv]; exact hp.2.2.1
  have hScFit : (getSlotD hi d.sSc).toNat + (getSlotD hi d.sNvars).toNat * 8 ≤ mem.size := by
    rw [hEqSc, hEqNv]; exact hp.2.2.2.1
  have hpvLt : (getSlotD hi d.sPv).toNat < (getSlotD hi d.sNvars).toNat := by
    rw [hEqPv, hEqNv]; exact hp.2.2.2.2.2.2.2
  obtain ⟨pcE, hiE, hpcE, hsteps, hszE, hPpE, hPres⟩ :=
    heapSiftUpCore_steps hc hpLim (getSlotD hi d.sPp).toNat pc hi mem hmem hhi hns hpc
      (hEqHp ▸ hp.2.1) hPsFit hScFit (hEqP ▸ hp.2.2.2.2.1) (hEqPp ▸ hp.2.2.2.2.2.1)
      (hEqPp ▸ hp.2.2.2.2.2.2.1) hpvLt (Nat.le_refl _)
  rw [heapSiftUpCore_congr (hsz2 := hp.1) (hH2 := hp.2.1) (hP2 := hp.2.2.1)
    (hS2 := hp.2.2.2.1) (hpL2 := hp.2.2.2.2.1) (hppL2 := hp.2.2.2.2.2.1)
    (h32_2 := hp.2.2.2.2.2.2.1) (hpv2 := hp.2.2.2.2.2.2.2)
    hEqHp hEqPs hEqSc hEqNv hEqVsc hEqP hEqPp hEqPv] at hsteps hPpE
  injection hexec with _ hhi' hmem'
  subst hhi' hmem'
  exact ⟨pcE, hiE, hpcE, hsteps,
    ss_frameLiveAgree_of_set hs.2.1 hns hc.1 hszE hPpE hPres⟩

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
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  unfold checkSortShiftAt at hchk
  cases hIns : checkSortShiftInsAt fn slice liveIn st with
  | none =>
    rw [hIns] at hchk
    cases hHeap : checkHeapSiftUpAt fn slice liveIn st with
    | none => rw [hHeap] at hchk; cases hchk
    | some hd =>
      rw [hHeap] at hchk; injection hchk with hdEq; subst hdEq
      unfold execSortShiftHi at hexec
      exact checkHeapSiftUpAt_sound hwf hcode hHeap hmem hhi hns hpc hexec
  | some dIns =>
    rw [hIns] at hchk; injection hchk with hdEq; subst dIns
    have hc := checkSortShiftInsAt_contract hwf hcode hIns
    unfold execSortShiftHi at hexec; rw [hc.1] at hexec
    obtain ⟨okJ, hexec⟩ := dite_ok_elim hexec
    obtain ⟨okB, hexec⟩ := dite_ok_elim hexec
    obtain ⟨okV, hexec⟩ := dite_ok_elim hexec
    obtain ⟨okK, hexec⟩ := dite_ok_elim hexec
    obtain ⟨hok, hexec⟩ := dite_ok_elim hexec
    have hp := sortShiftBounds_props hok
    have hlimN : (Frame.get hi desc.sJ okJ hhi + 1).toNat =
        (Frame.get hi desc.sJ okJ hhi).toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hp.2.2.1]
    have hEqJ := getSlotD_eq okJ hhi; have hEqB := getSlotD_eq okB hhi
    have hEqV := getSlotD_eq okV hhi; have hEqK := getSlotD_eq okK hhi
    have hfit : (getSlotD hi desc.sBase).toNat +
        (Frame.get hi desc.sJ okJ hhi + 1).toNat * 8 ≤ mem.size := by
      rw [hEqB, hlimN]; exact hp.2.2.2
    have hjLt : (getSlotD hi desc.sJ).toNat < (Frame.get hi desc.sJ okJ hhi + 1).toNat := by
      rw [hEqJ, hlimN]; exact Nat.lt_succ_self _
    obtain ⟨pcE, hiE, hpcE, hsteps, hszE, hJE, hPres⟩ :=
      sortShiftCore_steps hc (Frame.get hi desc.sJ okJ hhi + 1) (getSlotD hi desc.sJ).toNat
        pc hi mem hmem hhi hns hpc hfit (hEqJ ▸ hp.2.1) hjLt (Nat.le_refl _)
    rw [sortShiftCore_congr (hsz2 := hp.1) (hf2 := hlimN ▸ hp.2.2.2) (hp2 := hp.2.1)
      (hl2 := hlimN.symm ▸ Nat.lt_succ_self _) hEqB hEqK hEqJ hEqV] at hsteps hJE
    injection hexec with _ hhi' hmem'
    subst hhi' hmem'
    exact ⟨pcE, hiE, hpcE, hsteps,
      ss_frameLiveAgree_of_set okJ hns hc.2.1 hszE hJE hPres⟩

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
