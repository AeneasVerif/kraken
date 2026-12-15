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
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1; exact Or.inl ⟨h1.1, h, h1.2⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (b == key && a != key) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2; exact Or.inr ⟨h2.1, h, h2.2⟩
    · simp [h2] at h
public abbrev ind_u64_and_allOnes := @u64_and_allOnes_eq
public theorem indOk {hi : ByteArray} {ns : UInt16} {s : Slot}
    (hns : ns.toNat * 8 ≤ hi.size) (h : s.toNat < ns.toNat) : s.toNat * 8 + 7 < hi.size :=
  slotOk_of_lt hns h
public theorem indMeta {hi0 hi : ByteArray} {ns : UInt16}
    (hsz : hi.size = hi0.size) (hhi0 : hi0.size < USize.size) (hns0 : ns.toNat * 8 ≤ hi0.size) :
    hi.size < USize.size ∧ ns.toNat * 8 ≤ hi.size :=
  ⟨by rw [hsz]; exact hhi0, by rw [hsz]; exact hns0⟩
private theorem ba2 {a b : Bool} {R : Prop} (h : (a && b) = true)
    (k : a = true → b = true → R) : R :=
  let ⟨ha, hb⟩ := (Bool.and_eq_true a b).mp h; k ha hb
private theorem ba3 {a b c : Bool} {R : Prop} (h : (a && b && c) = true)
    (k : a = true → b = true → c = true → R) : R :=
  ba2 h fun h1 hc => ba2 h1 fun ha hb => k ha hb hc
private theorem ba4 {a b c d : Bool} {R : Prop} (h : (a && b && c && d) = true)
    (k : a = true → b = true → c = true → d = true → R) : R :=
  ba2 h fun h1 hd => ba3 h1 fun ha hb hc => k ha hb hc hd
private theorem ba5 {a b c d e : Bool} {R : Prop} (h : (a && b && c && d && e) = true)
    (k : a = true → b = true → c = true → d = true → e = true → R) : R :=
  ba2 h fun h1 he => ba4 h1 fun ha hb hc hd => k ha hb hc hd he
private theorem ba6 {a b c d e f : Bool} {R : Prop} (h : (a && b && c && d && e && f) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → R) : R :=
  ba2 h fun h1 hf => ba5 h1 fun ha hb hc hd he => k ha hb hc hd he hf
private theorem allCons {α : Type} {p : α → Bool} {x : α} {xs : List α} {R : Prop}
    (h : (x :: xs).all p = true) (k : p x = true → xs.all p = true → R) : R := ba2 h k
private theorem all3 {α : Type} {p : α → Bool} {a b c : α} {R : Prop}
    (h : [a, b, c].all p = true) (k : p a = true → p b = true → p c = true → R) : R :=
  allCons h fun ha h => allCons h fun hb h => allCons h fun hc _ => k ha hb hc
private theorem all6 {α : Type} {p : α → Bool} {a b c d e f : α} {R : Prop}
    (h : [a, b, c, d, e, f].all p = true)
    (k : p a = true → p b = true → p c = true → p d = true → p e = true → p f = true → R) : R :=
  allCons h fun ha h => allCons h fun hb h => allCons h fun hc h =>
    all3 h fun hd he hf => k ha hb hc hd he hf
private theorem all7 {α : Type} {p : α → Bool} {a b c d e f g : α} {R : Prop}
    (h : [a, b, c, d, e, f, g].all p = true)
    (k : p a = true → p b = true → p c = true → p d = true → p e = true → p f = true →
      p g = true → R) : R :=
  allCons h fun ha h => all6 h fun hb hc hd he hf hg => k ha hb hc hd he hf hg
private theorem all8 {α : Type} {p : α → Bool} {a b c d e f g i : α} {R : Prop}
    (h : [a, b, c, d, e, f, g, i].all p = true)
    (k : p a = true → p b = true → p c = true → p d = true → p e = true → p f = true →
      p g = true → p i = true → R) : R :=
  allCons h fun ha h => all7 h fun hb hc hd he hf hg hi => k ha hb hc hd he hf hg hi
private theorem allLt3 {ns : Nat} {a b c : Slot} {R : Prop}
    (h : [a, b, c].all (·.toNat < ns) = true)
    (k : a.toNat < ns → b.toNat < ns → c.toNat < ns → R) : R :=
  all3 h fun ha hb hc => k (of_decide_eq_true ha) (of_decide_eq_true hb) (of_decide_eq_true hc)
private theorem allLt6 {ns : Nat} {a b c d e f : Slot} {R : Prop}
    (h : [a, b, c, d, e, f].all (·.toNat < ns) = true)
    (k : a.toNat < ns → b.toNat < ns → c.toNat < ns → d.toNat < ns → e.toNat < ns →
      f.toNat < ns → R) : R :=
  all6 h fun ha hb hc hd he hf => k (of_decide_eq_true ha) (of_decide_eq_true hb)
    (of_decide_eq_true hc) (of_decide_eq_true hd) (of_decide_eq_true he) (of_decide_eq_true hf)
private theorem allLt7 {ns : Nat} {a b c d e f g : Slot} {R : Prop}
    (h : [a, b, c, d, e, f, g].all (·.toNat < ns) = true)
    (k : a.toNat < ns → b.toNat < ns → c.toNat < ns → d.toNat < ns → e.toNat < ns →
      f.toNat < ns → g.toNat < ns → R) : R :=
  allCons h fun ha h => allLt6 h fun hb hc hd he hf hg => k (of_decide_eq_true ha) hb hc hd he hf hg
private theorem allLt9 {ns : Nat} {a b c d e f g i j : Slot} {R : Prop}
    (h : [a, b, c, d, e, f, g, i, j].all (·.toNat < ns) = true)
    (k : a.toNat < ns → b.toNat < ns → c.toNat < ns → d.toNat < ns → e.toNat < ns →
      f.toNat < ns → g.toNat < ns → i.toNat < ns → j.toNat < ns → R) : R :=
  allCons h fun ha h => allCons h fun hb h => allLt7 h fun hc hd he hf hg hi hj =>
    k (of_decide_eq_true ha) (of_decide_eq_true hb) hc hd he hf hg hi hj
private theorem not_eq_false {b : Bool} (h : (!b) = true) : b = false := by cases b; rfl; cases h
private theorem allNotIn3 {t a b c : Slot} {R : Prop}
    (h : indSlotNotIn t [a, b, c] = true) (k : a ≠ t → b ≠ t → c ≠ t → R) : R :=
  all3 h fun ha hb hc => k (bne_iff_ne.mp ha) (bne_iff_ne.mp hb) (bne_iff_ne.mp hc)
private theorem allDead7 {row : Array Bool} {a b c d e f g : Slot} {R : Prop}
    (h : [a, b, c, d, e, f, g].all (fun t => !(row.getD t.toNat false)) = true)
    (k : row.getD a.toNat false = false → row.getD b.toNat false = false →
      row.getD c.toNat false = false → row.getD d.toNat false = false →
      row.getD e.toNat false = false → row.getD f.toNat false = false →
      row.getD g.toNat false = false → R) : R :=
  all7 h fun ha hb hc hd he hf hg => k (not_eq_false ha) (not_eq_false hb) (not_eq_false hc)
    (not_eq_false hd) (not_eq_false he) (not_eq_false hf) (not_eq_false hg)
private theorem baNe5 {p : Bool} {a1 b1 a2 b2 a3 b3 a4 b4 : Slot} {R : Prop}
    (h : (p && (a1 != b1) && (a2 != b2) && (a3 != b3) && (a4 != b4)) = true)
    (k : p = true → a1 ≠ b1 → a2 ≠ b2 → a3 ≠ b3 → a4 ≠ b4 → R) : R :=
  ba5 h fun hp h1 h2 h3 h4 =>
    k hp (bne_iff_ne.mp h1) (bne_iff_ne.mp h2) (bne_iff_ne.mp h3) (bne_iff_ne.mp h4)
private theorem baNe6 {p : Bool} {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Slot} {R : Prop}
    (h : (p && (a1 != b1) && (a2 != b2) && (a3 != b3) && (a4 != b4) && (a5 != b5)) = true)
    (k : p = true → a1 ≠ b1 → a2 ≠ b2 → a3 ≠ b3 → a4 ≠ b4 → a5 ≠ b5 → R) : R :=
  ba6 h fun hp h1 h2 h3 h4 h5 => k hp (bne_iff_ne.mp h1) (bne_iff_ne.mp h2) (bne_iff_ne.mp h3)
    (bne_iff_ne.mp h4) (bne_iff_ne.mp h5)
private theorem ind_lt_add1 {st k n sz : Nat} (h : st + n < sz) (hk : k + 1 ≤ n) :
    st + k + 1 < sz :=
  Nat.lt_of_le_of_lt (Nat.add_assoc st k 1 ▸ Nat.add_le_add_left hk st) h
private theorem ind_lt_add {st k n sz : Nat} (h : st + n < sz) (hk : k ≤ n) : st + k < sz :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hk st) h
private theorem ind_init_set {P : Prog} {pc0 pc1 : USize} {hi0 mem : ByteArray} {sz : Nat}
    {d : Slot} {v : UInt64} {hd : Frame.SlotOk hi0 d} {hhi0 : hi0.size < USize.size}
    (hsz0 : hi0.size = sz) (hstep : LocalSteps P pc0 hi0 mem pc1 (Frame.set hi0 d v hd hhi0) mem) :
    ∃ hi' : ByteArray, hi'.size = sz ∧ LocalSteps P pc0 hi0 mem pc1 hi' mem ∧
      (∀ s, getSlotD hi' s = if s = d then v else getSlotD hi0 s) :=
  ⟨_, (Frame.set_size ..).trans hsz0, hstep, fun _ => getSlotD_set hd hhi0⟩
private theorem ind_chain_set {P : Prog} {pc0 pc1 pc2 : USize} {hi0 hi1 mem : ByteArray} {sz : Nat}
    {d : Slot} {v : UInt64} {hd : Frame.SlotOk hi1 d} {hhi1 : hi1.size < USize.size}
    (hprev : LocalSteps P pc0 hi0 mem pc1 hi1 mem) (hsz1 : hi1.size = sz)
    (hstep : LocalSteps P pc1 hi1 mem pc2 (Frame.set hi1 d v hd hhi1) mem) :
    ∃ hi' : ByteArray, hi'.size = sz ∧ LocalSteps P pc0 hi0 mem pc2 hi' mem ∧
      (∀ s, getSlotD hi' s = if s = d then v else getSlotD hi1 s) :=
  ⟨_, (Frame.set_size ..).trans hsz1, hprev.trans hstep, fun _ => getSlotD_set hd hhi1⟩
private theorem ind_chain_m {P : Prog} {pc0 pc1 pc2 : USize} {hi0 hi1 mem hiR : ByteArray}
    {ns : UInt16} {d : Slot} {v : UInt64} {hd : Frame.SlotOk hi1 d} {hhi1 : hi1.size < USize.size}
    (hprev : LocalSteps P pc0 hi0 mem pc1 hi1 mem) (hsz1 : hi1.size = hiR.size)
    (hhiR : hiR.size < USize.size) (hnsR : ns.toNat * 8 ≤ hiR.size)
    (hstep : LocalSteps P pc1 hi1 mem pc2 (Frame.set hi1 d v hd hhi1) mem) :
    ∃ hi' : ByteArray, hi'.size = hiR.size ∧ hi'.size < USize.size ∧ ns.toNat * 8 ≤ hi'.size ∧
      LocalSteps P pc0 hi0 mem pc2 hi' mem ∧
      (∀ s, getSlotD hi' s = if s = d then v else getSlotD hi1 s) :=
  have hsz' : (Frame.set hi1 d v hd hhi1).size = hiR.size := (Frame.set_size ..).trans hsz1
  ⟨_, hsz', hsz'.symm ▸ hhiR, hsz'.symm ▸ hnsR, hprev.trans hstep, fun _ => getSlotD_set hd hhi1⟩
private theorem ind_get_same {hi' hi : ByteArray} {d : Slot} {v : UInt64}
    (h : ∀ s, getSlotD hi' s = if s = d then v else getSlotD hi s) : getSlotD hi' d = v :=
  (h d).trans (ite_eq_left rfl)
private theorem ind_get_ne {hi' hi : ByteArray} {d s : Slot} {v : UInt64}
    (h : ∀ t, getSlotD hi' t = if t = d then v else getSlotD hi t) (hne : s ≠ d) :
    getSlotD hi' s = getSlotD hi s :=
  (h s).trans (ite_eq_right hne)
private theorem dite_some_elim {P : Prop} [Decidable P] {α : Type} {x : α} {t : P → Option α}
    (h : (if hp : P then t hp else none) = some x) : ∃ hp : P, t hp = some x := by
  by_cases hp : P
  · exact ⟨hp, by rwa [dite_eq_left hp] at h⟩
  · rw [dite_eq_right hp] at h; cases h
private def IndLocalOut (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (pc : USize) (hi hi' mem mem' : ByteArray) (nextOff : Nat) : Prop :=
  ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
    LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
    FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi'
private theorem ind_step_add1_mask32 {i : UInt64} (hlt : i < 0xffffffff) :
    (i + 1) &&& 0xffffffff = i + 1 := by
  have hi : i.toNat < 2 ^ 32 - 1 := hlt
  have hlt32 : i.toNat + 1 < 2 ^ 32 := Nat.add_lt_of_lt_sub hi
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hlt32 (by decide))
  apply UInt64.toNat.inj; rw [UInt64.toNat_and]
  change ((i + 1).toNat &&& (2 ^ 32 - 1)) = (i + 1).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hadd.symm ▸ hlt32)]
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
public abbrev ind_frameLiveAgree_of_getSlotD := @frameLiveAgree_of_getSlotD
public abbrev ind_vmEvalCmp_eq0 := @sc_vmEvalCmp_eq0
public abbrev ind_step_ld1 := @kp_step_ld1
public abbrev ind_step_shlI := @kp_step_shlI
public abbrev ind_step_cmpI := @kp_step_cmpI
private abbrev ind_step_jnz := @kp_step_jnz
public abbrev ind_step_jeq := @kp_step_jeq
public abbrev ind_step_jult := @kp_step_jult
public abbrev ind_step_incjlt := @kp_step_incjlt
public abbrev ind_step_jmp := @kp_step_jmp
public abbrev IndCode := SliceCode
public abbrev ind_step_addM := @kp_step_addM64
public abbrev ind_step_addI := @kp_step_addI
public abbrev ind_step_mov := @kp_step_mov
private abbrev ind_step_movI := @kp_step_movI
public abbrev ind_step_jeqI := @kp_step_jeqI
public abbrev ind_step_jneI := @kp_step_jneI
public abbrev ind_step_jtst := @kp_step_jtst
public abbrev ind_step_st4x := @kp_step_st4x
private abbrev ind_step_st1 := @kp_step_st1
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
  have haddr : Frame.get hi b hb hhi + Frame.get hi i hiOk hhi + 0 =
      getSlotD hi b + getSlotD hi i := by
    rw [← getSlotD_eq hb hhi, ← getSlotD_eq hiOk hhi, UInt64.add_zero]
  exact kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl
    ⟨hd, hb, hiOk, fun _ _ _ => by rw [haddr]; exact hfit⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [ld1_off_congr (congrArg UInt64.toUSize haddr) (by rw [haddr]; exact hfit) hfit,
          ld1_and_255])
public theorem ind_step_ld4 {d a : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.ld4 d a 0xffffffff)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a)
    (hfit : (getSlotD hi a).toUSize.toNat + 3 < mem.size) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (ld4 mem (getSlotD hi a).toUSize hfit hsz) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl
    ⟨hd, ha, fun _ _ => by rwa [← getSlotD_eq ha hhi]⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [ld4_off_congr (congrArg UInt64.toUSize (getSlotD_eq ha hhi).symm)
          (by rwa [← getSlotD_eq ha hhi]) hfit (hsz := hsz), ld4_and_u32Max])
public theorem ind_step_ld4x {d b i : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.ld4x d b i 0 0xffffffff)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hfit : (indU32Addr (getSlotD hi b) (getSlotD hi i)).toUSize.toNat + 3 < mem.size) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (ld4 mem (indU32Addr (getSlotD hi b) (getSlotD hi i)).toUSize hfit hsz)
        hd hhi) mem ∧ (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_ld4x0 hwf hcode hins hpc hnext hsz hhi hd hb hiOk hfit
private theorem ind_step_subM {d a b : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.subM d a b 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a - getSlotD hi b) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha, hb⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi, u64_and_allOnes_eq])
private theorem ind_step_xor {d a b : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.xor d a b)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a ^^^ getSlotD hi b) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha, hb⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi])
public theorem ind_step_andI {d a : Slot} {imm : UInt64}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.andI d a imm)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a &&& imm) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi])
private theorem ind_step_sext {d a : Slot} {sh : UInt8}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.sext d a sh 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (VM.vmEvalSext sh 0xffffffffffffffff (getSlotD hi a)) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi])
private theorem ind_step_ashrI63 {d a : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.ashrI d a 63 0 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (indAshr63 (getSlotD hi a)) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha⟩
    (by dsimp only [vmStep0, VM.stepSafeAux, VM.vmEvalAshrI, indAshr63]
        rw [← getSlotD_eq ha hhi, u64_and_allOnes_eq]; rfl)
private theorem ind_step_negM {d a : Slot} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.negM d a 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (0 - getSlotD hi a) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, u64_and_allOnes_eq])
public theorem ind_step_select {d c a b : Slot}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.select d c a b)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hc : Frame.SlotOk hi c)
    (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (if getSlotD hi c != 0 then getSlotD hi a else getSlotD hi b) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, hc, ha, hb⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq hc hhi, ← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi])
private theorem ind_step_jne {a b : Slot} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.jne a b tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (if getSlotD hi a != getSlotD hi b then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_br hwf hcode hins hpc hnext hsz hhi rfl ⟨ha, hb⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi])
public theorem ind_step_jvge {b i : Slot} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.jvge b i tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hfit : (getSlotD hi b + getSlotD hi i).toUSize.toNat < mem.size) :
    let v := ld1 mem (getSlotD hi b + getSlotD hi i).toUSize hfit
    LocalSteps P pc hi mem (if (v &&& 0x80) == 0 then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  have haddr : Frame.get hi b hb hhi + Frame.get hi i hiOk hhi = getSlotD hi b + getSlotD hi i := by
    rw [← getSlotD_eq hb hhi, ← getSlotD_eq hiOk hhi]
  exact kp_step_br hwf hcode hins hpc hnext hsz hhi rfl
    ⟨hb, hiOk, fun _ _ _ => by rw [haddr]; exact hfit⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [ld1_off_congr (congrArg UInt64.toUSize haddr) (by rw [haddr]; exact hfit) hfit])
public theorem ind_step_jvgt {b i : Slot} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hins : slice[off]? = some (.jvgt b i tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hfit : (getSlotD hi b + getSlotD hi i).toUSize.toNat < mem.size) :
    let v := ld1 mem (getSlotD hi b + getSlotD hi i).toUSize hfit
    LocalSteps P pc hi mem (if v - 1 < 0x7f then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  have haddr : Frame.get hi b hb hhi + Frame.get hi i hiOk hhi = getSlotD hi b + getSlotD hi i := by
    rw [← getSlotD_eq hb hhi, ← getSlotD_eq hiOk hhi]
  exact kp_step_br hwf hcode hins hpc hnext hsz hhi rfl
    ⟨hb, hiOk, fun _ _ _ => by rw [haddr]; exact hfit⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [ld1_off_congr (congrArg UInt64.toUSize haddr) (by rw [haddr]; exact hfit) hfit])
public theorem ind_step_cmpI_ne0 {d a : Slot} {sh : UInt8} (hwf : Prog.wf P = true)
    (hcode : IndCode P fn slice) (hins : slice[off]? = some (.cmpI 1 d a 0 sh))
    (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (if getSlotD hi a != 0 then 1 else 0) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha⟩
    (by dsimp only [vmStep0, VM.stepSafeAux, VM.vmEvalCmp]; rw [← getSlotD_eq ha hhi]
        by_cases h : getSlotD hi a = 0 <;> simp [h] <;> rfl)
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
      rw [UInt64.toNat_shiftLeft, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_shiftLeft,
        show (2 : UInt64).toNat % 64 = 2 from rfl,
        show (1 : UInt64).toNat = 1 from rfl, show (4 : UInt64).toNat = 4 from rfl,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, show 2 ^ 2 = 4 from rfl,
        Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.one_mul,
        Nat.mod_add_mod])
    rw [hsh, UInt64.add_assoc]
  have hfit' : (Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< 2) + 4).toUSize.toNat + 3 <
      mem.size := by rw [← getSlotD_eq hb hhi, ← getSlotD_eq hiOk hhi, haddr]; exact hfit
  exact kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, hb, hiOk, fun _ _ _ => hfit'⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [ld4_off_congr (by rw [← getSlotD_eq hb hhi, ← getSlotD_eq hiOk hhi, haddr])
          hfit' hfit (hsz := hsz), ld4_and_u32Max])
public theorem ind_step_jsgt8 {a : Slot} {tgt : UInt32} (hwf : Prog.wf P = true)
    (hcode : IndCode P fn slice) (hins : slice[off]? = some (.jsgt8 a tgt))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (if (getSlotD hi a &&& 0xff) - 1 < 0x7f then tgt.toUSize else pc + 1)
      hi mem ∧ (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_br hwf hcode hins hpc hnext hsz hhi rfl ha
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi])

end IndSteps

/-! ## 2. Mode A (`u32_u8_scan`) Soundness -/
public structure IndU32U8IterContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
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
private def IndU32U8LoopOut (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (d : IndU32U8Desc) (pcC : USize) (hiC mem : ByteArray) (sz : Nat)
    (fnd : Bool) (iR cR vR : UInt64) : Prop :=
  ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + (if fnd then d.foundOff else d.exitOff) ∧
    LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = sz ∧
    getSlotD hiEnd d.sIdx = iR ∧ getSlotD hiEnd d.sCand = cR ∧
    (∀ sV, d.sVal? = some sV → getSlotD hiEnd sV = vR) ∧
    (∀ s : Slot, s.toNat < fn.numSlots.toNat → s ≠ d.sIdx → s ≠ d.sCand → d.sVal? ≠ some s →
      (liveIn.getD (if fnd then d.foundOff else d.exitOff) #[]).getD s.toNat false = true →
      getSlotD hiEnd s = getSlotD hiC s)
public theorem checkIndU32U8At_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32U8Desc}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkIndU32U8At fn slice liveIn st = some d) :
    IndU32U8IterContract P fn liveIn d := by
  refine checkIndU32U8At_spec hchk
    (fun sIdx sLim sArr sTbl sCand sVal cmpKind imm maskIdx foundPc backPc idx32
      hst5 hFndLe hs0 hs1 hbrCase hs3 hs4 hidx32 hcond hdEq => ?_)
    (fun sIdx sLim sArr sTbl sCand sOff tTmp a0 b0 cmpKind foundPc backPc
      hst4 hFndLe hs0 hs1 hbrCase hs3 hmOff hcond hdEq => ?_)
  · -- Form A1
    rw [hdEq]; dsimp only [indU32U8A1Cond] at hcond
    exact ba3 hcond fun h1 h2 h3 => ba4 h1 fun _ hBackEq hFSz hESz =>
      allLt6 h2 fun hIdxLt hLimLt hArrLt hTblLt hCandLt hValLt =>
      baNe5 h3 fun h3a hArrVal hTblCand hTblVal hCandVal =>
      baNe5 h3a fun h3b hLimCand hLimVal _ hArrCand =>
      baNe5 h3b fun h3c hICand hIVal _ _ =>
      ba3 h3c fun hILim hIArr hITbl => by
      have hBackEq := beq_iff_eq.mp hBackEq; have hFSz := beq_iff_eq.mp hFSz
      have hESz := beq_iff_eq.mp hESz
      have hILim := bne_iff_ne.mp hILim; have hIArr := bne_iff_ne.mp hIArr
      have hITbl := bne_iff_ne.mp hITbl
      refine ⟨hFSz, hESz, hIdxLt, hLimLt, hArrLt, hTblLt, hCandLt, (fun _ h => by cases h),
        (fun sV h => by
          by_cases hv : ((liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]).getD sVal.toNat false ||
            (liveIn.getD (st + 5) #[]).getD sVal.toNat false) = true
          · rw [ite_eq_left hv] at h; cases h; exact hValLt
          · rw [ite_eq_right hv] at h; cases h), ?_⟩
      intro pc hi mem hsz hhi hns hpc; dsimp only; intro h4 h1
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h4 h1 ⊢
      let cand := ld4 mem (indU32Addr (getSlotD hi sArr) (getSlotD hi sIdx)).toUSize
        (indAddr4Ok_lt hsz h4) hsz
      let v := ld1 mem (getSlotD hi sTbl + cand).toUSize (indAddr1Ok_lt hsz h1)
      obtain ⟨st0, hpc1⟩ := ind_step_ld4x hwf hcode hs0 hpc (ind_lt_add hst5 (by decide)) hsz hhi
        (slotOk_of_lt hns hCandLt) (slotOk_of_lt hns hArrLt) (slotOk_of_lt hns hIdxLt)
        (indAddr4Ok_lt hsz h4)
      obtain ⟨hi1, hsz1, hst1, hg1⟩ := ind_init_set rfl st0
      obtain ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
      have hTbl1 : getSlotD hi1 sTbl = getSlotD hi sTbl := ind_get_ne hg1 hTblCand
      have hCand1 : getSlotD hi1 sCand = cand := ind_get_same hg1
      have hfit1 : (getSlotD hi1 sTbl + getSlotD hi1 sCand).toUSize.toNat < mem.size := by
        rw [hTbl1, hCand1]; exact indAddr1Ok_lt hsz h1
      obtain ⟨st1, hpc2⟩ := ind_step_ld1x hwf hcode hs1 hpc1 (ind_lt_add1 hst5 (by decide)) hsz hhi1
        (slotOk_of_lt hns1 hValLt) (slotOk_of_lt hns1 hTblLt) (slotOk_of_lt hns1 hCandLt) hfit1
      rw [ld1_off_congr (by rw [hTbl1, hCand1]) hfit1 (indAddr1Ok_lt hsz h1)] at st1
      obtain ⟨hi2, hsz2, hst2, hg2⟩ := ind_chain_set hst1 hsz1 st1
      obtain ⟨hhi2, hns2⟩ := indMeta hsz2 hhi hns
      have h2Val : getSlotD hi2 sVal = v := ind_get_same hg2
      have h2Cand : getSlotD hi2 sCand = cand := (ind_get_ne hg2 hCandVal).trans hCand1
      have hpres2 : ∀ s : Slot, s ≠ sCand → s ≠ sVal → getSlotD hi2 s = getSlotD hi s :=
        fun s hC hV => (ind_get_ne hg2 hV).trans (ind_get_ne hg1 hC)
      have hst2br : LocalSteps P (pc + 1 + 1) hi2 mem
            (if indU8Hit cmpKind imm v then foundPc.toUSize else pc + 1 + 1 + 1) hi2 mem ∧
          (pc + 1 + 1 + 1).toNat = fn.entry.toNat + (st + 3) := by
        rcases hbrCase with ⟨rfl, hs2⟩ | ⟨rfl, hs2⟩
        · obtain ⟨s2, hp3⟩ := ind_step_jneI hwf hcode hs2 hpc2 (ind_lt_add1 hst5 (by decide)) hsz
            hhi2 (slotOk_of_lt hns2 hValLt)
          rw [h2Val] at s2; exact ⟨s2, hp3⟩
        · obtain ⟨s2, hp3⟩ := ind_step_jeqI hwf hcode hs2 hpc2 (ind_lt_add1 hst5 (by decide)) hsz
            hhi2 (slotOk_of_lt hns2 hValLt)
          rw [h2Val] at s2; exact ⟨s2, hp3⟩
      obtain ⟨st2, hpc3⟩ := hst2br
      by_cases hhit : indU8Hit cmpKind imm v = true
      · rw [ite_eq_left hhit] at st2; rw [ite_eq_left hhit]
        refine ⟨foundPc.toUSize, hi2,
          by rw [UInt32.toNat_toUSize, Nat.add_sub_of_le hFndLe],
          hst2.trans st2, hsz2, hpres2 sIdx hICand hIVal, h2Cand,
          (fun sV hsV => by
            by_cases hv : ((liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]).getD sVal.toNat
              false || (liveIn.getD (st + 5) #[]).getD sVal.toNat false) = true
            · rw [ite_eq_left hv] at hsV; cases hsV; exact h2Val
            · rw [ite_eq_right hv] at hsV; cases hsV),
          fun s _ _ hC hV hlv => hpres2 s hC fun heq => by
            subst heq; apply hV
            have hOr : ((liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]).getD s.toNat false ||
              (liveIn.getD (st + 5) #[]).getD s.toNat false) = true := by rw [hlv]; rfl
            rw [ite_eq_left hOr]⟩
      · rw [ite_eq_right hhit] at st2; rw [ite_eq_right hhit]
        intro hnw; have okI2 := slotOk_of_lt hns2 hIdxLt
        obtain ⟨st3, hpc4⟩ := ind_step_addI hwf hcode hs3 hpc3 (ind_lt_add1 hst5 (by decide)) hsz
          hhi2 okI2 okI2
        have hstepMask : (getSlotD hi sIdx + 1) &&& maskIdx = getSlotD hi sIdx + 1 := by
          by_cases hm32 : maskIdx == 0xffffffff
          · simp only [hm32, ↓reduceIte, Option.some.injEq] at hidx32; subst hidx32
            simp only [beq_iff_eq] at hm32; subst hm32
            rw [ite_eq_left rfl] at hnw; exact ind_step_add1_mask32 hnw
          · simp only [hm32, Bool.false_eq_true, ↓reduceIte] at hidx32
            by_cases hm64 : maskIdx == 0xffffffffffffffff
            · simp only [hm64, ↓reduceIte, Option.some.injEq] at hidx32; subst hidx32
              simp only [beq_iff_eq] at hm64; subst hm64; exact ind_u64_and_allOnes _
            · simp [hm64] at hidx32
        rw [hpres2 sIdx hICand hIVal, hstepMask] at st3
        obtain ⟨hi3, hsz3, hst3, hg3⟩ := ind_chain_set (hst2.trans st2) hsz2 st3
        obtain ⟨hhi3, hns3⟩ := indMeta hsz3 hhi hns
        obtain ⟨st4, hpc5⟩ := ind_step_jult hwf hcode hs4 hpc4 (ind_lt_add1 hst5 (by decide)) hsz
          hhi3 (slotOk_of_lt hns3 hIdxLt) (slotOk_of_lt hns3 hLimLt)
        have h3Idx : getSlotD hi3 sIdx = getSlotD hi sIdx + 1 := ind_get_same hg3
        have hpres3 : ∀ s : Slot, s ≠ sIdx → s ≠ sCand → s ≠ sVal →
            getSlotD hi3 s = getSlotD hi s := fun s hI hC hV =>
          (ind_get_ne hg3 hI).trans (hpres2 s hC hV)
        have h3Lim : getSlotD hi3 sLim = getSlotD hi sLim := hpres3 sLim hILim.symm hLimCand hLimVal
        rw [h3Idx, h3Lim] at st4
        refine ⟨if getSlotD hi sIdx + 1 < getSlotD hi sLim then backPc.toUSize
            else pc + 1 + 1 + 1 + 1 + 1, hi3, ?_, hst3.trans st4, hsz3, h3Idx,
          (ind_get_ne hg3 hICand.symm).trans h2Cand,
          h3Lim, hpres3 sArr hIArr.symm hArrCand hArrVal,
          hpres3 sTbl hITbl.symm hTblCand hTblVal, (fun _ h => by cases h),
          (fun sV hsV => by
            by_cases hv : ((liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]).getD sVal.toNat
              false || (liveIn.getD (st + 5) #[]).getD sVal.toNat false) = true
            · rw [ite_eq_left hv] at hsV; cases hsV; exact (ind_get_ne hg3 hIVal.symm).trans h2Val
            · rw [ite_eq_right hv] at hsV; cases hsV),
          fun s _ hI hC hV hlv => hpres3 s hI hC fun heq => by
            subst heq; apply hV
            have hOr : ((liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]).getD s.toNat false ||
              (liveIn.getD (st + 5) #[]).getD s.toNat false) = true :=
              Or.elim hlv (fun h => by rw [h]; rfl) (fun h => by rw [h]; exact Bool.or_true _)
            rw [ite_eq_left hOr]⟩
        by_cases hlt : getSlotD hi sIdx + 1 < getSlotD hi sLim
        · rw [ite_eq_left hlt, ite_eq_left hlt, UInt32.toNat_toUSize, hBackEq]
        · rw [ite_eq_right hlt, ite_eq_right hlt, hpc5]
  · -- Form A2
    rw [hdEq]; dsimp only [indU32U8A2Cond] at hcond
    exact ba4 hcond fun h1 h2 h3 hDead => ba4 h1 fun _ hBackEq hFSz hESz =>
      ba2 h2 fun h2a htTmpLt => allLt6 h2a fun hIdxLt hLimLt hArrLt hTblLt hCandLt hOffLt =>
      baNe6 h3 fun h3a htIdx htLim htArr htTbl htOff =>
      baNe6 h3a fun h3b hArrCand _ hTblCand _ hCandOff =>
      baNe6 h3b fun h3c _ _ hLimCand _ _ =>
      baNe5 h3c fun hILim hIArr hITbl hICand hIOff => by
      have hBackEq := beq_iff_eq.mp hBackEq; have hFSz := beq_iff_eq.mp hFSz
      have hESz := beq_iff_eq.mp hESz
      have htTmpLt := of_decide_eq_true htTmpLt; have hILim := bne_iff_ne.mp hILim
      have hDeadP : tTmp = sCand ∨
          ((liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]).getD tTmp.toNat false = false ∧
           (liveIn.getD (st + 4) #[]).getD tTmp.toNat false = false) := by
        rcases (Bool.or_eq_true ..).mp hDead with h | h
        · exact Or.inl (beq_iff_eq.mp h)
        · exact Or.inr (ba2 h fun hf he => ⟨not_eq_false hf, not_eq_false he⟩)
      refine ⟨hFSz, hESz, hIdxLt, hLimLt, hArrLt, hTblLt, hCandLt,
        (fun sO h => by cases h; exact hOffLt), (fun _ h => by cases h), ?_⟩
      intro pc hi mem hsz hhi hns hpc; dsimp only; intro h4 h1
      simp only [Option.isSome_some, ↓reduceIte] at h4 h1 ⊢
      let cand := ld4 mem (indU32Addr (getSlotD hi sArr)
        (getSlotD hi sOff + getSlotD hi sIdx)).toUSize (indAddr4Ok_lt hsz h4) hsz
      let v := ld1 mem (getSlotD hi sTbl + cand).toUSize (indAddr1Ok_lt hsz h1)
      have okIdx0 := slotOk_of_lt hns hIdxLt; have okOff0 := slotOk_of_lt hns hOffLt
      have okA0 : Frame.SlotOk hi a0 := by
        rcases indCommArg?_spec hmOff with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
      have okB0 : Frame.SlotOk hi b0 := by
        rcases indCommArg?_spec hmOff with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
      obtain ⟨st0, hpc1⟩ := ind_step_addM hwf hcode hs0 hpc (ind_lt_add hst4 (by decide)) hsz hhi
        (slotOk_of_lt hns htTmpLt) okA0 okB0
      have hAddV : getSlotD hi a0 + getSlotD hi b0 = getSlotD hi sOff + getSlotD hi sIdx := by
        rcases indCommArg?_spec hmOff with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · exact UInt64.add_comm ..
        · rfl
      rw [hAddV] at st0; obtain ⟨hi1, hsz1, hst1, hg1⟩ := ind_init_set rfl st0
      obtain ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
      have hArr1 : getSlotD hi1 sArr = getSlotD hi sArr := ind_get_ne hg1 htArr.symm
      have hTmp1 : getSlotD hi1 tTmp = getSlotD hi sOff + getSlotD hi sIdx := ind_get_same hg1
      have hfit4 : (indU32Addr (getSlotD hi1 sArr) (getSlotD hi1 tTmp)).toUSize.toNat + 3 <
          mem.size := by rw [hArr1, hTmp1]; exact indAddr4Ok_lt hsz h4
      obtain ⟨st1, hpc2⟩ := ind_step_ld4x hwf hcode hs1 hpc1 (ind_lt_add1 hst4 (by decide)) hsz hhi1
        (slotOk_of_lt hns1 hCandLt) (slotOk_of_lt hns1 hArrLt) (slotOk_of_lt hns1 htTmpLt) hfit4
      rw [ld4_off_congr (by rw [hArr1, hTmp1]) hfit4 (indAddr4Ok_lt hsz h4)] at st1
      obtain ⟨hi2, hsz2, hst2, hg2⟩ := ind_chain_set hst1 hsz1 st1
      obtain ⟨hhi2, hns2⟩ := indMeta hsz2 hhi hns
      have h2Cand : getSlotD hi2 sCand = cand := ind_get_same hg2
      have hpres2 : ∀ s : Slot, s ≠ sCand → s ≠ tTmp → getSlotD hi2 s = getSlotD hi s :=
        fun s hC hT => (ind_get_ne hg2 hC).trans (ind_get_ne hg1 hT)
      have h2Tbl : getSlotD hi2 sTbl = getSlotD hi sTbl := hpres2 sTbl hTblCand htTbl.symm
      have hfit1 : (getSlotD hi2 sTbl + getSlotD hi2 sCand).toUSize.toNat < mem.size := by
        rw [h2Tbl, h2Cand]; exact indAddr1Ok_lt hsz h1
      have hld1Eq : ld1 mem (getSlotD hi2 sTbl + getSlotD hi2 sCand).toUSize hfit1 = v :=
        ld1_off_congr (by rw [h2Tbl, h2Cand]) hfit1 _
      have hst2br : LocalSteps P (pc + 1 + 1) hi2 mem
            (if indU8Hit cmpKind 0 v then foundPc.toUSize else pc + 1 + 1 + 1) hi2 mem ∧
          (pc + 1 + 1 + 1).toNat = fn.entry.toNat + (st + 3) := by
        rcases hbrCase with ⟨rfl, hs2⟩ | ⟨rfl, hs2⟩
        · obtain ⟨s2, hp3⟩ := ind_step_jvge hwf hcode hs2 hpc2 (ind_lt_add1 hst4 (by decide)) hsz
            hhi2 (slotOk_of_lt hns2 hTblLt) (slotOk_of_lt hns2 hCandLt) hfit1
          rw [hld1Eq] at s2; exact ⟨s2, hp3⟩
        · obtain ⟨s2, hp3⟩ := ind_step_jvgt hwf hcode hs2 hpc2 (ind_lt_add1 hst4 (by decide)) hsz
            hhi2 (slotOk_of_lt hns2 hTblLt) (slotOk_of_lt hns2 hCandLt) hfit1
          rw [hld1Eq] at s2; exact ⟨by simpa [indU8Hit] using s2, hp3⟩
      obtain ⟨st2, hpc3⟩ := hst2br
      by_cases hhit : indU8Hit cmpKind 0 v = true
      · rw [ite_eq_left hhit] at st2; rw [ite_eq_left hhit]
        refine ⟨foundPc.toUSize, hi2,
          by rw [UInt32.toNat_toUSize, Nat.add_sub_of_le hFndLe],
          hst2.trans st2, hsz2, hpres2 sIdx hICand htIdx.symm, h2Cand,
          (fun _ h => by cases h), fun s _ _ hC _ hlv => hpres2 s hC fun heq => by
            subst heq; rcases hDeadP with rfl | ⟨hf, _⟩
            · exact hC rfl
            · rw [hf] at hlv; cases hlv⟩
      · rw [ite_eq_right hhit] at st2; rw [ite_eq_right hhit]
        intro _
        obtain ⟨st3, hpc4⟩ := ind_step_incjlt hwf hcode hs3 hpc3 (ind_lt_add1 hst4 (by decide)) hsz
          hhi2 (slotOk_of_lt hns2 hIdxLt) (slotOk_of_lt hns2 hLimLt) hILim
        rw [hpres2 sIdx hICand htIdx.symm, hpres2 sLim hLimCand htLim.symm] at st3
        obtain ⟨hi3, hsz3, hst3, hg3⟩ := ind_chain_set (hst2.trans st2) hsz2 st3
        have hpres3 : ∀ s : Slot, s ≠ sIdx → s ≠ sCand → s ≠ tTmp →
            getSlotD hi3 s = getSlotD hi s := fun s hI hC hT =>
          (ind_get_ne hg3 hI).trans (hpres2 s hC hT)
        refine ⟨if getSlotD hi sIdx + 1 < getSlotD hi sLim then backPc.toUSize
            else pc + 1 + 1 + 1 + 1, hi3, ?_, hst3, hsz3,
          ind_get_same hg3, (ind_get_ne hg3 hICand.symm).trans h2Cand,
          hpres3 sLim hILim.symm hLimCand htLim.symm,
          hpres3 sArr hIArr.symm hArrCand htArr.symm,
          hpres3 sTbl hITbl.symm hTblCand htTbl.symm,
          (fun sO h => by cases h; exact hpres3 sOff hIOff.symm hCandOff.symm htOff.symm),
          (fun _ h => by cases h),
          fun s _ hI hC _ hlv => hpres3 s hI hC fun heq => by
            subst heq; rcases hDeadP with rfl | ⟨hf, he⟩
            · exact hC rfl
            · rcases hlv with h | h
              · rw [hf] at h; cases h
              · rw [he] at h; cases h⟩
        by_cases hlt : getSlotD hi sIdx + 1 < getSlotD hi sLim
        · rw [ite_eq_left hlt, ite_eq_left hlt, UInt32.toNat_toUSize, hBackEq]
        · rw [ite_eq_right hlt, ite_eq_right hlt, hpc4]
public theorem execIndU32U8_local_of_contract {P : Prog} {fn : FnInfo}
    {liveIn : Array (Array Bool)} {d : IndU32U8Desc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hc : IndU32U8IterContract P fn liveIn d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndU32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have okIdx := indOk hns hc.sIdxLt; have okLim := indOk hns hc.sLimLt
  have okArr := indOk hns hc.sArrLt; have okTbl := indOk hns hc.sTblLt
  have okCand := indOk hns hc.sCandLt
  unfold execIndU32U8Hi at hexec; dsimp only at hexec
  rw [dite_eq_left hsz, dite_eq_left okIdx, dite_eq_left okLim, dite_eq_left okArr,
    dite_eq_left okTbl, dite_eq_left okCand] at hexec
  let off : UInt64 := match d.sOff? with | none => 0 | some sO => getSlotD hi sO
  have hoffEq : (match d.sOff? with
      | none => some 0
      | some sO => if hO : sO.toNat * 8 + 7 < hi.size then some (Frame.get hi sO hO hhi) else none)
      = some off := by
    cases hsO : d.sOff? with
    | none => simp [off, hsO]
    | some sO =>
      have okO := indOk hns (hc.sOffLt sO hsO); simp [off, hsO, okO, getSlotD_eq okO hhi]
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
    obtain ⟨found, iF, candF, vF⟩ := res; rw [hcore] at hexec; dsimp only at hexec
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
        IndU32U8LoopOut P fn liveIn d pcC hiC mem hi.size fnd iR cR vR := by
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
        simp only [h1, ↓reduceDIte] at hrun; have h4C : indAddr4Ok mem.size.toUInt64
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
        have hst := hc.step1 pcC hiC mem hsz hhiC hnsC hpcC h4C h1C; dsimp only at hst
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
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hrun'; obtain ⟨pcN, hiN, hpcN, hstN, hszN, hrest⟩ := hst'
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
              · exact Nat.add_lt_of_lt_sub (show (getSlotD hiC d.sIdx).toNat < 2 ^ 64 - 1 from hnw)
              · exact Nat.lt_trans
                  (Nat.add_lt_of_lt_sub (show (getSlotD hiC d.sIdx).toNat < 2 ^ 32 - 1 from hnw))
                  (by decide)
            have hinc : (getSlotD hiC d.sIdx + 1).toNat = (getSlotD hiC d.sIdx).toNat + 1 := by
              rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
              exact Nat.mod_eq_of_lt hno
            have hltN : (getSlotD hiC d.sIdx).toNat + 1 < (getSlotD hi d.sLim).toNat := hinc ▸ hlt1
            have hdec : (getSlotD hi d.sLim).toNat - (getSlotD hiC d.sIdx + 1).toNat < n := by
              rw [hinc]; exact Nat.lt_of_lt_of_le
                (Nat.sub_lt_sub_left (Nat.lt_of_succ_lt hltN) (Nat.lt_succ_self _)) hle
            obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hCE, hVE, hPE⟩ :=
              ih ((getSlotD hi d.sLim).toNat - (getSlotD hiC d.sIdx + 1).toNat) hdec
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
            simp only [hlt1, ↓reduceIte] at hpcN; obtain ⟨rfl, rfl, rfl, rfl⟩ := hrun'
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
      simp only [hsV, KernelLinOut.ok.injEq] at hexec; obtain ⟨rfl, rfl, rfl⟩ := hexec
      refine ⟨rfl, pcE, hiE, hpcE, hstE,
        ind_frameLiveAgree_of_getSlotD hLiveSz
          (hszE.symm ▸ hns) (hszE.symm ▸ hhi) (r2.2.symm ▸ hns) (r2.2.symm ▸ hhi) fun s hs hlv =>
          (getSlotD_indSetSz_elim (fun h => h ▸ hCE.symm) fun hC =>
            getSlotD_indSetSz_elim (fun h => h ▸ hIE.symm) fun hI =>
              (hPE s hs hI hC (by rw [hsV]; intro he; cases he) hlv).symm).symm⟩
    | some sV =>
      simp only [hsV] at hexec; obtain ⟨okV, hexec⟩ := dite_ok_elim hexec
      simp only [KernelLinOut.ok.injEq] at hexec; obtain ⟨rfl, rfl, rfl⟩ := hexec
      let r3 := indSetSz hi.size hhi r2.1 r2.2 sV vF okV
      refine ⟨rfl, pcE, hiE, hpcE, hstE,
        ind_frameLiveAgree_of_getSlotD hLiveSz
          (hszE.symm ▸ hns) (hszE.symm ▸ hhi) (r3.2.symm ▸ hns) (r3.2.symm ▸ hhi) fun s hs hlv =>
          (getSlotD_indSetSz_elim (fun h => h ▸ (hVE sV hsV).symm) fun hV =>
            getSlotD_indSetSz_elim (fun h => h ▸ hCE.symm) fun hC =>
              getSlotD_indSetSz_elim (fun h => h ▸ hIE.symm) fun hI =>
                (hPE s hs hI hC (by rw [hsV]; exact fun he => hV (Option.some.inj he).symm)
                  hlv).symm).symm⟩

/-! ## 3. Mode B1 (`i32_abs_i8_scan`) Soundness -/
public theorem indI32AbsScanCore_none_ne_fail {vb : UInt64} {mem : ByteArray}
    {hsz : mem.size < USize.size} {pR l32R lR sgR ixR voR : UInt64} :
    ∀ (f : Nat) (p l : UInt64),
      indI32AbsScanCore vb none mem hsz f p l ≠ some (.fail, pR, l32R, lR, sgR, ixR, voR)
  | 0, _, _, hc => by cases hc
  | f + 1, p, l, hc => by
    unfold indI32AbsScanCore at hc; dsimp only at hc; obtain ⟨h1, hc⟩ := dite_some_elim hc
    by_cases hneg : indIsNeg64 ((indSext8 (ld1 mem _ (indAddr1Ok_lt hsz h1)) ^^^
        indAshr63 (indSext32 l)) - indAshr63 (indSext32 l)) = true
    · rw [ite_eq_left hneg] at hc
      obtain ⟨h4, hc⟩ := dite_some_elim hc
      by_cases hnz : (ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz h4) hsz != 0) = true
      · rw [ite_eq_left hnz] at hc; exact indI32AbsScanCore_none_ne_fail f _ _ hc
      · rw [ite_eq_right hnz] at hc; cases hc
    · rw [ite_eq_right hneg] at hc; cases hc
private def IndBody12Out (P : Prog) (fn : FnInfo) (st : Nat)
    (sP sLit32 sLit sSign sIdx sVal sValOut sCmp : Slot) (contPc pcC : USize)
    (hiC mem : ByteArray) (lit sign idx valOut : UInt64) : Prop :=
  ∃ hi11 pc12, hi11.size = hiC.size ∧ pc12.toNat = fn.entry.toNat + (st + 12) ∧
    LocalSteps P pcC hiC mem (if indIsNeg64 valOut then contPc else pc12) hi11 mem ∧
    getSlotD hi11 sP = getSlotD hiC sP + 4 ∧ getSlotD hi11 sValOut = valOut ∧
    getSlotD hi11 sLit = lit ∧ getSlotD hi11 sIdx = idx ∧
    (sSign ≠ sValOut → getSlotD hi11 sSign = sign) ∧
    (sLit32 ≠ sSign → sLit32 ≠ sValOut → getSlotD hi11 sLit32 = getSlotD hiC sLit32) ∧
    (∀ s : Slot, s ≠ sP → s ≠ sLit → s ≠ sSign → s ≠ sIdx → s ≠ sVal → s ≠ sValOut →
      s ≠ sCmp → getSlotD hi11 s = getSlotD hiC s)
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
    IndBody12Out P fn st sP sLit32 sLit sSign sIdx sVal sValOut sCmp contPc.toUSize pcC hiC mem
      lit sign idx valOut := by
  rcases hBds with ⟨hPLt, hVbLt, hL32Lt, hLitLt, hSignLt, hIdxLt, hValLt, hValOutLt, hCmpLt⟩
  rcases hDisj with ⟨hPL32, hPLit, hPSign, hPIdx, hPVal, hPVO, hPCmp, hVbLit, hVbSign, hVbIdx,
    hLitL32, hLitSign, hLitIdx, hLitVal, hLitVO, hLitCmp, hSignIdx, hSignVal, hSignCmp,
    hIdxL32, hIdxVal, hIdxVO, hIdxCmp, hVOCmp, hL32Cmp, hValEqOr⟩
  let lit := indSext32 (getSlotD hiC sLit32); let sign := indAshr63 lit
  let idx := getSlotD hiC sVb + ((lit ^^^ sign) - sign)
  let raw := ld1 mem idx.toUSize (indAddr1Ok_lt hsz h1)
  let sval := indSext8 raw; let valOut := (sval ^^^ sign) - sign
  obtain ⟨st0, hpc1⟩ := ind_step_sext hwf hcode hs0 hpcC (ind_lt_add hst12 (by decide)) hsz hhiC
    (slotOk_of_lt hnsC hLitLt) (slotOk_of_lt hnsC hL32Lt)
  rw [ind_sext32_eq] at st0; obtain ⟨hi1, hsz1, hst1, hg1⟩ := ind_init_set rfl st0
  obtain ⟨hhi1, hns1⟩ := indMeta hsz1 hhiC hnsC
  obtain ⟨st1, hpc2⟩ := ind_step_ashrI63 hwf hcode hs1 hpc1 (ind_lt_add1 hst12 (by decide)) hsz
    hhi1 (slotOk_of_lt hns1 hSignLt) (slotOk_of_lt hns1 hLitLt)
  rw [ind_get_same hg1] at st1
  obtain ⟨hi2, hsz2, hhi2, hns2, hst2, hg2⟩ := ind_chain_m hst1 hsz1 hhiC hnsC st1
  have okLit2 := slotOk_of_lt hns2 hLitLt; have okSign2 := slotOk_of_lt hns2 hSignLt
  have okA2 : Frame.SlotOk hi2 a2 := by rcases hXor2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have okB2 : Frame.SlotOk hi2 b2 := by rcases hXor2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  obtain ⟨st2, hpc3⟩ := ind_step_xor hwf hcode hs2 hpc2 (ind_lt_add1 hst12 (by decide)) hsz hhi2
    (slotOk_of_lt hns2 hIdxLt) okA2 okB2
  have hLit2 : getSlotD hi2 sLit = lit := (ind_get_ne hg2 hLitSign).trans (ind_get_same hg1)
  have hSign2 : getSlotD hi2 sSign = sign := ind_get_same hg2
  have hXor2V : getSlotD hi2 a2 ^^^ getSlotD hi2 b2 = lit ^^^ sign := by
    rcases hXor2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hLit2, hSign2]
    · rw [hLit2, hSign2, UInt64.xor_comm]
  rw [hXor2V] at st2
  obtain ⟨hi3, hsz3, hhi3, hns3, hst3, hg3⟩ := ind_chain_m hst2 hsz2 hhiC hnsC st2
  obtain ⟨st3, hpc4⟩ := ind_step_subM hwf hcode hs3 hpc3 (ind_lt_add1 hst12 (by decide)) hsz hhi3
    (slotOk_of_lt hns3 hIdxLt) (slotOk_of_lt hns3 hIdxLt) (slotOk_of_lt hns3 hSignLt)
  have hSign3 : getSlotD hi3 sSign = sign := (ind_get_ne hg3 hSignIdx).trans hSign2
  rw [ind_get_same hg3, hSign3] at st3
  obtain ⟨hi4, hsz4, hhi4, hns4, hst4, hg4⟩ := ind_chain_m hst3 hsz3 hhiC hnsC st3
  have okIdx4 := slotOk_of_lt hns4 hIdxLt; have okVb4 := slotOk_of_lt hns4 hVbLt
  have okA4 : Frame.SlotOk hi4 a4 := by
    rcases indCommArg?_spec hmVb with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  have okB4 : Frame.SlotOk hi4 b4 := by
    rcases indCommArg?_spec hmVb with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  obtain ⟨st4, hpc5⟩ := ind_step_addM hwf hcode hs4 hpc4 (ind_lt_add1 hst12 (by decide)) hsz hhi4
    okIdx4 okA4 okB4
  have hVb4 : getSlotD hi4 sVb = getSlotD hiC sVb :=
    (ind_get_ne hg4 hVbIdx).trans ((ind_get_ne hg3 hVbIdx).trans
      ((ind_get_ne hg2 hVbSign).trans (ind_get_ne hg1 hVbLit)))
  have hAdd4V : getSlotD hi4 a4 + getSlotD hi4 b4 = idx := by
    rcases indCommArg?_spec hmVb with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [ind_get_same hg4, hVb4, UInt64.add_comm]
    · rw [ind_get_same hg4, hVb4]
  rw [hAdd4V] at st4
  obtain ⟨hi5, hsz5, hhi5, hns5, hst5, hg5⟩ := ind_chain_m hst4 hsz4 hhiC hnsC st4
  have hIdx5 : getSlotD hi5 sIdx = idx := ind_get_same hg5
  have hfit5 : (getSlotD hi5 sIdx).toUSize.toNat < mem.size := by
    rw [hIdx5]; exact indAddr1Ok_lt hsz h1
  obtain ⟨st5, hpc6⟩ := ind_step_ld1 hwf hcode hs5 hpc5 (ind_lt_add1 hst12 (by decide)) hsz hhi5
    (slotOk_of_lt hns5 hValLt) (slotOk_of_lt hns5 hIdxLt) hfit5
  rw [ld1_off_congr (congrArg UInt64.toUSize hIdx5) hfit5 (indAddr1Ok_lt hsz h1)] at st5
  obtain ⟨hi6, hsz6, hhi6, hns6, hst6, hg6⟩ := ind_chain_m hst5 hsz5 hhiC hnsC st5
  obtain ⟨st6, hpc7⟩ := ind_step_sext hwf hcode hs6 hpc6 (ind_lt_add1 hst12 (by decide)) hsz hhi6
    (slotOk_of_lt hns6 hValLt) (slotOk_of_lt hns6 hValLt)
  rw [ind_get_same hg6, ind_sext8_eq] at st6
  obtain ⟨hi7, hsz7, hhi7, hns7, hst7, hg7⟩ := ind_chain_m hst6 hsz6 hhiC hnsC st6
  have okVal7 := slotOk_of_lt hns7 hValLt; have okSign7 := slotOk_of_lt hns7 hSignLt
  have okA7 : Frame.SlotOk hi7 a7 := by rcases hXor7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have okB7 : Frame.SlotOk hi7 b7 := by rcases hXor7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  obtain ⟨st7, hpc8⟩ := ind_step_xor hwf hcode hs7 hpc7 (ind_lt_add1 hst12 (by decide)) hsz hhi7
    okVal7 okA7 okB7
  have hSign7 : getSlotD hi7 sSign = sign :=
    (ind_get_ne hg7 hSignVal).trans ((ind_get_ne hg6 hSignVal).trans
      ((ind_get_ne hg5 hSignIdx).trans ((ind_get_ne hg4 hSignIdx).trans hSign3)))
  have hXor7V : getSlotD hi7 a7 ^^^ getSlotD hi7 b7 = sval ^^^ sign := by
    rcases hXor7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ind_get_same hg7, hSign7]
    · rw [ind_get_same hg7, hSign7, UInt64.xor_comm]
  rw [hXor7V] at st7
  obtain ⟨hi8, hsz8, hhi8, hns8, hst8, hg8⟩ := ind_chain_m hst7 hsz7 hhiC hnsC st7
  obtain ⟨st8, hpc9⟩ := ind_step_subM hwf hcode hs8 hpc8 (ind_lt_add1 hst12 (by decide)) hsz hhi8
    (slotOk_of_lt hns8 hValOutLt) (slotOk_of_lt hns8 hValLt) (slotOk_of_lt hns8 hSignLt)
  have hSign8 : getSlotD hi8 sSign = sign := (ind_get_ne hg8 hSignVal).trans hSign7
  rw [ind_get_same hg8, hSign8] at st8
  obtain ⟨hi9, hsz9, hhi9, hns9, hst9, hg9⟩ := ind_chain_m hst8 hsz8 hhiC hnsC st8
  have hpres9 : ∀ s, s ≠ sLit → s ≠ sSign → s ≠ sIdx → s ≠ sVal → s ≠ sValOut →
      getSlotD hi9 s = getSlotD hiC s := fun s hL hSg hIx hV hVO =>
    (ind_get_ne hg9 hVO).trans ((ind_get_ne hg8 hV).trans ((ind_get_ne hg7 hV).trans
      ((ind_get_ne hg6 hV).trans ((ind_get_ne hg5 hIx).trans ((ind_get_ne hg4 hIx).trans
        ((ind_get_ne hg3 hIx).trans ((ind_get_ne hg2 hSg).trans (ind_get_ne hg1 hL))))))))
  obtain ⟨st9, hpc10⟩ := ind_step_addI hwf hcode hs9 hpc9 (ind_lt_add1 hst12 (by decide)) hsz hhi9
    (slotOk_of_lt hns9 hPLt) (slotOk_of_lt hns9 hPLt)
  rw [hpres9 sP hPLit hPSign hPIdx hPVal hPVO, ind_u64_and_allOnes] at st9
  obtain ⟨hi10, hsz10, hhi10, hns10, hst10, hg10⟩ := ind_chain_m hst9 hsz9 hhiC hnsC st9
  obtain ⟨st10, hpc11⟩ := ind_step_cmpI hwf hcode hs10 hpc10 (ind_lt_add1 hst12 (by decide)) hsz
    hhi10 (slotOk_of_lt hns10 hCmpLt) (slotOk_of_lt hns10 hValOutLt)
  have hVO10 : getSlotD hi10 sValOut = valOut :=
    (ind_get_ne hg10 hPVO.symm).trans (ind_get_same hg9)
  rw [hVO10] at st10
  obtain ⟨hi11, hsz11, hhi11, hns11, hst11, hg11⟩ := ind_chain_m hst10 hsz10 hhiC hnsC st10
  obtain ⟨st11, hpc12⟩ := ind_step_jnz hwf hcode hs11 hpc11 (ind_lt_add1 hst12 (by decide)) hsz
    hhi11 (slotOk_of_lt hns11 hCmpLt)
  rw [ind_get_same hg11, ind_vmEvalCmp_slt0] at st11
  refine ⟨hi11, _, hsz11, hpc12, hst11.trans st11,
    (ind_get_ne hg11 hPCmp).trans (ind_get_same hg10),
    (ind_get_ne hg11 hVOCmp).trans hVO10,
    (ind_get_ne hg11 hLitCmp).trans ((ind_get_ne hg10 hPLit.symm).trans
      ((ind_get_ne hg9 hLitVO).trans ((ind_get_ne hg8 hLitVal).trans
        ((ind_get_ne hg7 hLitVal).trans ((ind_get_ne hg6 hLitVal).trans
          ((ind_get_ne hg5 hLitIdx).trans ((ind_get_ne hg4 hLitIdx).trans
            ((ind_get_ne hg3 hLitIdx).trans hLit2)))))))),
    (ind_get_ne hg11 hIdxCmp).trans ((ind_get_ne hg10 hPIdx.symm).trans
      ((ind_get_ne hg9 hIdxVO).trans ((ind_get_ne hg8 hIdxVal).trans
        ((ind_get_ne hg7 hIdxVal).trans ((ind_get_ne hg6 hIdxVal).trans hIdx5))))),
    fun hne => (ind_get_ne hg11 hSignCmp).trans ((ind_get_ne hg10 hPSign.symm).trans
      ((ind_get_ne hg9 hne).trans hSign8)),
    fun hS hVO =>
      have hV : sLit32 ≠ sVal := by rcases hValEqOr with rfl | ⟨h1', _⟩; exact hVO; exact h1'.symm
      (ind_get_ne hg11 hL32Cmp).trans ((ind_get_ne hg10 hPL32.symm).trans
        (hpres9 sLit32 hLitL32.symm hS hIdxL32.symm hV hVO)),
    fun s hP hL hSg hIx hV hVO hC =>
      (ind_get_ne hg11 hC).trans ((ind_get_ne hg10 hP).trans (hpres9 s hL hSg hIx hV hVO))⟩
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
  rw [dite_eq_left hsz, dite_eq_left okP, dite_eq_left okVb, dite_eq_left okL32,
    dite_eq_left okLit, dite_eq_left okSign, dite_eq_left okIdx, dite_eq_left okVO] at hexec
  have hexec' : (match indI32AbsScanCore (Frame.get hi sVb okVb hhi) (sUnit?.map (getSlotD hi)) mem
      hsz 65536 (Frame.get hi sP okP hhi) (Frame.get hi sLit32 okL32 hhi) with
      | none => KernelLinOut.fallback hi mem
      | some (ex, pF, lit32F, litF, signF, idxF, valOutF) =>
        let r1 := indSetSz hi.size hhi hi rfl sLit32 lit32F okL32
        let r2 := indSetSz hi.size hhi r1.1 r1.2 sLit litF okLit
        let r3 := indSetSz hi.size hhi r2.1 r2.2 sSign signF okSign
        let r4 := indSetSz hi.size hhi r3.1 r3.2 sIdx idxF okIdx
        let r5 := indSetSz hi.size hhi r4.1 r4.2 sValOut valOutF okVO
        let r6 := indSetSz hi.size hhi r5.1 r5.2 sP pF okP
        match ex with
        | .nonNeg => .ok (st + 12) r6.1 mem
        | .zero => .ok zeroOff (indSetSz hi.size hhi r6.1 r6.2 sLit32 lit32F okL32).1 mem
        | .fail => .ok failOff (indSetSz hi.size hhi r6.1 r6.2 sLit32 lit32F okL32).1 mem) =
      .ok nextOff hi' mem' := by
    cases sUnit? with
    | none => exact hexec
    | some sU =>
      have okU := indOk hns (hULt sU rfl); dsimp only at hexec ⊢
      rwa [dite_eq_left okU, ← getSlotD_eq okU hhi] at hexec
  cases hc : indI32AbsScanCore (Frame.get hi sVb okVb hhi) (sUnit?.map (getSlotD hi)) mem hsz 65536
      (Frame.get hi sP okP hhi) (Frame.get hi sLit32 okL32 hhi) with
  | none => rw [hc] at hexec'; cases hexec'
  | some res =>
    obtain ⟨ex, pF, lit32F, litF, signF, idxF, valOutF⟩ := res
    rw [hc] at hexec'; dsimp only at hexec'
    refine ⟨ex, pF, lit32F, litF, signF, idxF, valOutF, rfl, ?_⟩
    cases ex <;> (injection hexec' with h1 h2 h3; exact ⟨h1.symm, h2.symm, h3.symm⟩)
private def IndAbsScanLoopOut (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (st zeroOff failOff sz : Nat) (sP sLit32 sLit sSign sIdx sValOut : Slot)
    (pcC : USize) (hiC mem : ByteArray)
    (exR : IndAbsExit) (pR l32R lR sgR ixR voR : UInt64) : Prop :=
  let exOff := indAbsExitOff st zeroOff failOff exR
  ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + exOff ∧
    LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = sz ∧
    getSlotD hiEnd sP = pR ∧ getSlotD hiEnd sLit = lR ∧ getSlotD hiEnd sIdx = ixR ∧
    (sSign ≠ sValOut → (exR = .nonNeg ∨ sSign ≠ sLit32) → getSlotD hiEnd sSign = sgR) ∧
    ((exR = .nonNeg ∨ sValOut ≠ sLit32) → getSlotD hiEnd sValOut = voR) ∧
    ((exR ≠ .nonNeg ∨ (sLit32 ≠ sSign ∧ sLit32 ≠ sValOut)) → getSlotD hiEnd sLit32 = l32R) ∧
    (∀ s : Slot, s.toNat < fn.numSlots.toNat →
      s ≠ sP → s ≠ sLit32 → s ≠ sLit → s ≠ sSign → s ≠ sIdx → s ≠ sValOut →
      (liveIn.getD exOff #[]).getD s.toNat false = true → getSlotD hiEnd s = getSlotD hiC s)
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
  show mem' = mem ∧ IndLocalOut P fn liveIn pc hi hi' mem mem nextOff
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  exact checkIndI32AbsScanAt_spec hchk fun sP sVb sLit32 sLit sSign sIdx sVal sValOut sCmp
      a2 b2 a4 b4 a7 b7 contPc sUnit? zeroOff failOff hst12 hContLe
      hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hmVb hXor2 hXor7 hContSpec hcond hdEq => by
    rw [hdEq] at hpc hexec; dsimp only [indAbsScanCond] at hcond
    exact ba5 hcond fun hUnitOk hPcs hBds hDisj hDead =>
      ba3 hPcs fun _ hNnSz hZrSz =>
      allLt9 hBds fun hPLt hVbLt hL32Lt hLitLt hSignLt hIdxLt hValLt hValOutLt hCmpLt =>
      ba2 hDisj fun d0 hValEqOr =>
      baNe5 d0 fun d1 hIdxVO hIdxCmp hVOCmp hL32Cmp =>
      baNe6 d1 fun d2 hSignIdx hSignVal hSignCmp hIdxL32 hIdxVal =>
      baNe6 d2 fun d3 hLitSign hLitIdx hLitVal hLitVO hLitCmp =>
      baNe6 d3 fun d4 hVbIdx hVbVal hVbVO hVbCmp hLitL32 =>
      baNe6 d4 fun d5 hPVO hPCmp hVbL32 hVbLit hVbSign =>
      baNe6 d5 fun hPVb hPL32 hPLit hPSign hPIdx hPVal =>
      ba2 hDead fun hCmpDead hValDead => by
      have hNnSz := beq_iff_eq.mp hNnSz; have hZrSz := beq_iff_eq.mp hZrSz
      have hPVb := bne_iff_ne.mp hPVb
      have hValEqOrP : sVal = sValOut ∨ (sVal ≠ sLit32 ∧ sVal ≠ sValOut) := by
        rcases (Bool.or_eq_true ..).mp hValEqOr with h | h
        · exact Or.inl (beq_iff_eq.mp h)
        · exact Or.inr (ba2 h fun h1 h2 => ⟨bne_iff_ne.mp h1, bne_iff_ne.mp h2⟩)
      have hCmpDeadP : (liveIn.getD (st + 12) #[]).getD sCmp.toNat false = false ∧
          (liveIn.getD zeroOff #[]).getD sCmp.toNat false = false ∧
          (sUnit?.isSome = true → (liveIn.getD failOff #[]).getD sCmp.toNat false = false) :=
        ba3 hCmpDead fun h1 h2 h3 => ⟨not_eq_false h1, not_eq_false h2, fun hIs => by
          rw [ite_eq_left hIs] at h3; exact not_eq_false h3⟩
      have hValDeadP : sVal = sValOut ∨
          ((liveIn.getD (st + 12) #[]).getD sVal.toNat false = false ∧
           (liveIn.getD zeroOff #[]).getD sVal.toNat false = false ∧
           (sUnit?.isSome = true → (liveIn.getD failOff #[]).getD sVal.toNat false = false)) := by
        rcases (Bool.or_eq_true ..).mp hValDead with h | h
        · exact Or.inl (beq_iff_eq.mp h)
        · exact Or.inr (ba3 h fun h1 h2 h3 => ⟨not_eq_false h1, not_eq_false h2, fun hIs => by
            rw [ite_eq_left hIs] at h3; exact not_eq_false h3⟩)
      have okP := indOk hns hPLt; have okVb := indOk hns hVbLt; have okL32 := indOk hns hL32Lt
      have okLit := indOk hns hLitLt; have okSign := indOk hns hSignLt
      have okIdx := indOk hns hIdxLt; have okVO := indOk hns hValOutLt
      let unit? : Option UInt64 := sUnit?.map (getSlotD hi)
      have hULt : ∀ sU, sUnit? = some sU → sU.toNat < fn.numSlots.toNat := fun sU hsU => by
        rw [hsU] at hUnitOk; exact ba4 hUnitOk fun h1 _ _ _ => of_decide_eq_true h1
      obtain ⟨ex, pF, lit32F, litF, signF, idxF, valOutF, hcore, hexecOut⟩ :=
        execIndI32AbsScanHi_unpack hsz hhi hns okP okVb okL32 okLit okSign okIdx okVO hULt hexec
      have hloop : ∀ (fuel : Nat) (pcC : USize) (hiC : ByteArray),
            hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
            getSlotD hiC sVb = getSlotD hi sVb →
            (∀ sU, sUnit? = some sU → getSlotD hiC sU = getSlotD hi sU) →
            ∀ (exR : IndAbsExit) (pR l32R lR sgR ixR voR : UInt64),
            indI32AbsScanCore (getSlotD hi sVb) unit? mem hsz fuel
              (getSlotD hiC sP) (getSlotD hiC sLit32) = some (exR, pR, l32R, lR, sgR, ixR, voR) →
            IndAbsScanLoopOut P fn liveIn st zeroOff failOff hi.size sP sLit32 sLit sSign sIdx
              sValOut pcC hiC mem exR pR l32R lR sgR ixR voR := by
        intro fuel; induction fuel with
        | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; cases h
        | succ f ih =>
          intro pcC hiC hszC hpcC hVbC hUC exR pR l32R lR sgR ixR voR hrun
          obtain ⟨hhiC, hnsC⟩ := indMeta hszC hhi hns
          unfold indI32AbsScanCore at hrun; dsimp only at hrun
          obtain ⟨h1, hrun⟩ := dite_some_elim hrun; have h1C : indAddr1Ok mem.size.toUInt64
              (getSlotD hiC sVb + ((indSext32 (getSlotD hiC sLit32) ^^^
                indAshr63 (indSext32 (getSlotD hiC sLit32))) -
                indAshr63 (indSext32 (getSlotD hiC sLit32)))) = true := by rwa [hVbC]
          obtain ⟨hi11, pc12, hsz11C, hpc12, h011, h11P, h11VO, h11Lit, h11Idx, h11Sign,
            h11L32, h11Pres⟩ := indAbsScan_body12 hwf hcode hst12 hsz hhiC hnsC hpcC
              hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hmVb hXor2 hXor7
              ⟨hPLt, hVbLt, hL32Lt, hLitLt, hSignLt, hIdxLt, hValLt, hValOutLt, hCmpLt⟩
              ⟨hPL32, hPLit, hPSign, hPIdx, hPVal, hPVO, hPCmp, hVbLit, hVbSign, hVbIdx,
                hLitL32, hLitSign, hLitIdx, hLitVal, hLitVO, hLitCmp, hSignIdx, hSignVal, hSignCmp,
                hIdxL32, hIdxVal, hIdxVO, hIdxCmp, hVOCmp, hL32Cmp, hValEqOrP⟩ h1C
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
              · rw [hCmpDeadP.1] at hl; cases hl
              · rw [hCmpDeadP.2.1] at hl; cases hl
              · rw [hCmpDeadP.2.2 hIs] at hl; cases hl
            have hV : s ≠ sVal := fun heq => by
              subst heq; rcases hValDeadP with rfl | ⟨h1', h2', h3'⟩
              · exact hVO rfl
              · rcases hlv with hl | hl | ⟨hIs, hl⟩
                · rw [h1'] at hl; cases hl
                · rw [h2'] at hl; cases hl
                · rw [h3' hIs] at hl; cases hl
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
          · rw [ite_eq_left hneg] at h011 hrun0
            have hpcCont : contPc.toUSize.toNat =
                fn.entry.toNat + (contPc.toNat - fn.entry.toNat) := by
              rw [UInt32.toNat_toUSize, Nat.add_sub_of_le hContLe]
            have h11Vb : getSlotD hi11 sVb = getSlotD hi sVb :=
              (h11Pres sVb hPVb.symm hVbLit hVbSign hVbIdx hVbVal hVbVO hVbCmp).trans hVbC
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
                IndAbsScanLoopOut P fn liveIn st zeroOff failOff hi.size sP sLit32 sLit sSign sIdx
                  sValOut pcC hiC mem exR pR l32R lR sgR ixR voR := by
              intro tOff pcT hiT backPc ht2 hzrEq hpcT hszT hstT ht0 ht1 hbk hTP hTLit hTIdx hTVb
                hTSg hTVO hTU hTPres htrun
              obtain ⟨hhiT, hnsT⟩ := indMeta hszT hhi hns
              obtain ⟨h4, htrun⟩ := dite_some_elim htrun; dsimp only at htrun
              have hfit4 : (getSlotD hiT sP).toUSize.toNat + 3 < mem.size := by
                rw [hTP]; exact indAddr4Ok_lt hsz h4
              obtain ⟨stt0, hpcT1⟩ := ind_step_ld4 hwf hcode ht0 hpcT
                (ind_lt_add ht2 (by decide)) hsz hhiT (slotOk_of_lt hnsT hL32Lt)
                (slotOk_of_lt hnsT hPLt) hfit4
              let nxt := ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz h4) hsz
              rw [ld4_off_congr (congrArg UInt64.toUSize hTP) hfit4 (indAddr4Ok_lt hsz h4)] at stt0
              obtain ⟨hiN, hszN, hstN, hgN⟩ := ind_chain_set hstT hszT stt0
              obtain ⟨hhiN, hnsN⟩ := indMeta hszN hhi hns
              obtain ⟨stt1, hpcT2⟩ := ind_step_jneI hwf hcode ht1 hpcT1
                (ind_lt_add1 ht2 (by decide)) hsz hhiN (slotOk_of_lt hnsN hL32Lt)
              rw [ind_get_same hgN] at stt1
              have hNP : getSlotD hiN sP = p + 4 := (ind_get_ne hgN hPL32).trans hTP
              have hNL32 : getSlotD hiN sLit32 = nxt := ind_get_same hgN
              by_cases hnz : (nxt != 0) = true
              · rw [ite_eq_left hnz] at stt1 htrun
                have hNVb : getSlotD hiN sVb = getSlotD hi sVb :=
                  (ind_get_ne hgN hVbL32).trans hTVb
                have hNU : ∀ sU, sUnit? = some sU → getSlotD hiN sU = getSlotD hi sU :=
                  fun sU hsU => let ⟨h1', h2'⟩ := hTU sU hsU; (ind_get_ne hgN h2').trans h1'
                obtain ⟨pcE, hiE, hpcE, hstRest, hszE, hPE, hLE, hIxE, hSgE, hVOE, hL32E, hPrE⟩ :=
                  ih backPc.toUSize hiN hszN (by rw [UInt32.toNat_toUSize, hbk]) hNVb hNU
                    exR pR l32R lR sgR ixR voR (by rw [hNP, hNL32]; exact htrun)
                refine ⟨pcE, hiE, hpcE, (hstN.trans stt1).trans hstRest,
                  hszE, hPE, hLE, hIxE, hSgE, hVOE, hL32E,
                  fun s hs hP hL32 hL hSg hIx hVO hlv =>
                    (hPrE s hs hP hL32 hL hSg hIx hVO (by cases exR <;> exact hlv)).trans
                      ((ind_get_ne hgN hL32).trans (hTPres s hP hL32 hL hSg hIx hVO (by
                        cases exR with
                        | nonNeg => exact Or.inl hlv
                        | zero => exact Or.inr (Or.inl hlv)
                        | fail =>
                          cases hsU : sUnit? with
                          | none =>
                            simp only [unit?, hsU, Option.map_none] at htrun
                            exact (indI32AbsScanCore_none_ne_fail f _ _ htrun).elim
                          | some _ => exact Or.inr (Or.inr ⟨by simp, hlv⟩))))⟩
              · rw [ite_eq_right hnz] at stt1 htrun
                simp only [Option.some.injEq, Prod.mk.injEq] at htrun
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := htrun
                refine ⟨pcT + 1 + 1, hiN, by rw [hpcT2, indAbsExitOff, hzrEq],
                  hstN.trans stt1, hszN, hNP, (ind_get_ne hgN hLitL32).trans hTLit,
                  (ind_get_ne hgN hIdxL32).trans hTIdx,
                  fun h1' h2' =>
                    have hne : sSign ≠ sLit32 := by rcases h2' with h | h; cases h; exact h
                    (ind_get_ne hgN hne).trans (hTSg h1' hne),
                  fun h1' =>
                    have hne : sValOut ≠ sLit32 := by rcases h1' with h | h; cases h; exact h
                    (ind_get_ne hgN hne).trans (hTVO hne),
                  fun _ => hNL32,
                  fun s _ hP hL32 hL hSg hIx hVO hlv =>
                    (ind_get_ne hgN hL32).trans
                      (hTPres s hP hL32 hL hSg hIx hVO (Or.inr (Or.inl hlv)))⟩
            cases hsU : sUnit? with
            | some sU =>
              simp only [unit?, hsU, Option.map_some] at hrun0
              obtain ⟨hc4, hzrEq, aU, bU, failPc, backPc, hc0, hc1, hc2, hc3, hmU, hbk, hflLe,
                hflEq⟩ := hContSpec.1 sU hsU
              rw [hsU] at hUnitOk; exact ba4 hUnitOk fun hULt' _ _ hUNotIn =>
                all8 hUNotIn fun hUP hUL32 hULit hUSg hUIx hUV hUVO hUCmp => by
                have hULt' := of_decide_eq_true hULt'
                have hUP := bne_iff_ne.mp hUP; have hUL32 := bne_iff_ne.mp hUL32
                have hULit := bne_iff_ne.mp hULit; have hUSg := bne_iff_ne.mp hUSg
                have hUIx := bne_iff_ne.mp hUIx; have hUV := bne_iff_ne.mp hUV
                have hUVO := bne_iff_ne.mp hUVO; have hUCmp := bne_iff_ne.mp hUCmp
                obtain ⟨stc0, hpcC1⟩ := ind_step_negM hwf hcode hc0 hpcCont
                  (ind_lt_add hc4 (by decide)) hsz hhi11 (slotOk_of_lt hns11 hL32Lt)
                  (slotOk_of_lt hns11 hLitLt)
                rw [h11Lit] at stc0
                let negLit := 0 - lit
                obtain ⟨hi12, hsz12, hst12, hg12⟩ := ind_chain_set h011 hsz11 stc0
                obtain ⟨hhi12, hns12⟩ := indMeta hsz12 hhi hns
                have okL32_12 := slotOk_of_lt hns12 hL32Lt; have okU_12 := slotOk_of_lt hns12 hULt'
                have okAU : Frame.SlotOk hi12 aU := by
                  rcases indCommArg?_spec hmU with ⟨ha, _, _⟩ | ⟨_, ha, _⟩ <;>
                    rw [ha] <;> assumption
                have okBU : Frame.SlotOk hi12 bU := by
                  rcases indCommArg?_spec hmU with ⟨_, hb, _⟩ | ⟨hb, _, _⟩ <;>
                    rw [hb] <;> assumption
                obtain ⟨stc1, hpcC2⟩ := ind_step_jeq hwf hcode hc1 hpcC1
                  (ind_lt_add1 hc4 (by decide)) hsz hhi12 okAU okBU
                have h12U : getSlotD hi12 sU = getSlotD hi sU :=
                  (ind_get_ne hg12 hUL32.symm).trans
                    ((h11Pres sU hUP.symm hULit.symm hUSg.symm hUIx.symm hUV.symm hUVO.symm
                      hUCmp.symm).trans (hUC sU hsU))
                have hjeqV : (getSlotD hi12 aU == getSlotD hi12 bU) =
                    (getSlotD hi sU == negLit) := by
                  rcases indCommArg?_spec hmU with ⟨ha, hb, _⟩ | ⟨hb, ha, _⟩
                  · rw [ha, hb, ind_get_same hg12, h12U, u64_beq_comm]
                  · rw [ha, hb, ind_get_same hg12, h12U]
                rw [hjeqV] at stc1; have hrunU : (if (getSlotD hi sU == negLit) = true then
                    some (.fail, p + 4, negLit, lit, sign, idx, valOut)
                  else if h4 : indAddr4Ok mem.size.toUInt64 (p + 4) = true then
                    let nxt := ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz h4) hsz
                    if (nxt != 0) = true then
                      indI32AbsScanCore (getSlotD hi sVb) unit? mem hsz f (p + 4) nxt
                    else some (.zero, p + 4, nxt, lit, sign, idx, valOut)
                  else none) = some (exR, pR, l32R, lR, sgR, ixR, voR) := by
                  simpa only [unit?, hsU, Option.map_some] using hrun0
                by_cases hfl : (getSlotD hi sU == negLit) = true
                · rw [ite_eq_left hfl] at stc1 hrunU
                  simp only [Option.some.injEq, Prod.mk.injEq] at hrunU
                  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hrunU
                  refine ⟨failPc.toUSize, hi12,
                    by rw [UInt32.toNat_toUSize, indAbsExitOff, hflEq, Nat.add_sub_of_le hflLe],
                    hst12.trans stc1, hsz12,
                    (ind_get_ne hg12 hPL32).trans h11P,
                    (ind_get_ne hg12 hLitL32).trans h11Lit,
                    (ind_get_ne hg12 hIdxL32).trans h11Idx,
                    fun h1' h2' =>
                      have hne : sSign ≠ sLit32 := by rcases h2' with h | h; cases h; exact h
                      (ind_get_ne hg12 hne).trans (h11Sign h1'),
                    fun h1' =>
                      have hne : sValOut ≠ sLit32 := by rcases h1' with h | h; cases h; exact h
                      (ind_get_ne hg12 hne).trans h11VO,
                    fun _ => ind_get_same hg12,
                    fun s _ hP hL32 hL hSg hIx hVO hlv =>
                      (ind_get_ne hg12 hL32).trans
                        (h11PresLive s hP hL32 hL hSg hIx hVO (Or.inr (Or.inr ⟨by simp [hsU],
                          hlv⟩)))⟩
                · rw [ite_eq_right hfl] at stc1 hrunU
                  have hc4' : contPc.toNat - fn.entry.toNat + 2 + 2 < slice.size :=
                    Nat.add_assoc (contPc.toNat - fn.entry.toNat) 2 2 ▸ hc4
                  have hzrEq' : zeroOff = contPc.toNat - fn.entry.toNat + 2 + 2 :=
                    hzrEq.trans (Nat.add_assoc (contPc.toNat - fn.entry.toNat) 2 2).symm
                  exact hTail (contPc.toNat - fn.entry.toNat + 2) (contPc.toUSize + 1 + 1) hi12
                    backPc hc4' hzrEq' hpcC2 hsz12 (hst12.trans stc1) hc2 hc3 hbk
                    ((ind_get_ne hg12 hPL32).trans h11P)
                    ((ind_get_ne hg12 hLitL32).trans h11Lit)
                    ((ind_get_ne hg12 hIdxL32).trans h11Idx)
                    ((ind_get_ne hg12 hVbL32).trans h11Vb)
                    (fun h1' h2' => (ind_get_ne hg12 h2').trans (h11Sign h1'))
                    (fun h1' => (ind_get_ne hg12 h1').trans h11VO)
                    (fun sU' h' => by
                      rw [hsU] at h'; injection h' with h'; subst sU'; exact ⟨h12U, hUL32.symm⟩)
                    (fun s hP hL32 hL hSg hIx hVO hlv =>
                      (ind_get_ne hg12 hL32).trans (h11PresLive s hP hL32 hL hSg hIx hVO hlv))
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
          · rw [ite_eq_right hneg] at hrun0 h011
            simp only [Option.some.injEq, Prod.mk.injEq] at hrun0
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
      have hExit7 : ∀ (exOff : Nat), ex ≠ .nonNeg →
          (liveIn.getD exOff #[]).size = fn.numSlots.toNat →
          (∀ s : Slot, s.toNat < fn.numSlots.toNat → s ≠ sP → s ≠ sLit32 → s ≠ sLit → s ≠ sSign →
            s ≠ sIdx → s ≠ sValOut → (liveIn.getD exOff #[]).getD s.toNat false = true →
            getSlotD hiE s = getSlotD hi s) →
          FrameLiveAgree fn.numSlots (liveIn.getD exOff #[]) hiE
            (indSetSz hi.size hhi r6.1 r6.2 sLit32 lit32F okL32).1 := fun exOff hne hSz hP' =>
        ind_frameLiveAgree_of_getSlotD hSz (hszE.symm ▸ hns) (hszE.symm ▸ hhi)
          ((indSetSz hi.size hhi r6.1 r6.2 sLit32 lit32F okL32).2.symm ▸ hns)
          ((indSetSz hi.size hhi r6.1 r6.2 sLit32 lit32F okL32).2.symm ▸ hhi) fun s hs hlv =>
        (getSlotD_indSetSz_elim (fun h => h ▸ (hL32E (Or.inl hne)).symm) fun hL32 =>
          getSlotD_indSetSz_elim (fun h => h ▸ hPE.symm) fun hP =>
            getSlotD_indSetSz_elim (fun h => by subst h; exact (hVOE (Or.inr hL32)).symm) fun hVO =>
              getSlotD_indSetSz_elim (fun h => h ▸ hIxE.symm) fun hIx =>
                getSlotD_indSetSz_elim (fun h => by subst h; exact (hSgE hVO (Or.inr hL32)).symm)
                  fun hSg =>
                  getSlotD_indSetSz_elim (fun h => h ▸ hLE.symm) fun hL =>
                    getSlotD_indSetSz_elim (fun h => absurd h hL32) fun _ =>
                      (hP' s hs hP hL32 hL hSg hIx hVO hlv).symm).symm
      cases ex with
      | nonNeg =>
        obtain ⟨hno, hhi'Eq, rfl⟩ := hexecOut; rw [hno, hhi'Eq]
        refine ⟨rfl, pcE, hiE, hpcE, hstE,
          ind_frameLiveAgree_of_getSlotD hNnSz (hszE.symm ▸ hns) (hszE.symm ▸ hhi)
            (r6.2.symm ▸ hns) (r6.2.symm ▸ hhi) fun s hs hlv =>
          (getSlotD_indSetSz_elim (fun h => h ▸ hPE.symm) fun hP =>
            getSlotD_indSetSz_elim (fun h => h ▸ (hVOE (Or.inl rfl)).symm) fun hVO =>
              getSlotD_indSetSz_elim (fun h => h ▸ hIxE.symm) fun hIx =>
                getSlotD_indSetSz_elim (fun h => by subst h; exact (hSgE hVO (Or.inl rfl)).symm)
                  fun hSg =>
                  getSlotD_indSetSz_elim (fun h => h ▸ hLE.symm) fun hL =>
                    getSlotD_indSetSz_elim
                      (fun h => by subst h; exact (hL32E (Or.inr ⟨hSg, hVO⟩)).symm)
                      fun hL32 => (hPrE s hs hP hL32 hL hSg hIx hVO hlv).symm).symm⟩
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
            rw [hsU] at hUnitOk
            exact ba4 hUnitOk fun _ _ hFl _ => beq_iff_eq.mp (by simpa [hsU] using hFl)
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
private theorem ind_nat_toUInt64_toNat {n : Nat} (h : n < USize.size) :
    n.toUInt64.toNat = n := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h USize.size_le)
private theorem ind_sub_mul4_step {a b n : Nat} (h : b - a = (n + 1) * 4) :
    a + 4 ≤ b ∧ b - (a + 4) = n * 4 ∧ (b - (a + 4)) % 4 = 0 := by
  have hge : 4 ≤ b - a := h ▸ Nat.le_mul_of_pos_left 4 (Nat.succ_pos n)
  have hab : a ≤ b := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp
    (Nat.lt_of_lt_of_le (by decide : 0 < 4) hge))
  have hle : a + 4 ≤ b := Nat.add_comm 4 a ▸ Nat.add_le_of_le_sub hab hge
  have hsub : b - (a + 4) = n * 4 := by
    rw [← Nat.sub_sub, h, Nat.succ_mul, Nat.add_sub_cancel]
  exact ⟨hle, hsub, hsub ▸ Nat.mul_mod_left n 4⟩
private theorem ind_sub_div4_init {a b : Nat} (hlt : a < b) (hmod : (b - a) % 4 = 0) :
    b - a = ((b - a) / 4 - 1 + 1) * 4 := by
  have hpos : 0 < b - a := Nat.sub_pos_of_lt hlt; have hdm : b - a = (b - a) / 4 * 4 := by
    have h1 := Nat.div_add_mod (b - a) 4
    rw [hmod, Nat.add_zero, Nat.mul_comm] at h1; exact h1.symm
  have hq : 0 < (b - a) / 4 := Nat.pos_of_ne_zero fun hz => by
    rw [hz, Nat.zero_mul] at hdm; exact Nat.ne_of_gt hpos hdm
  rw [Nat.sub_add_cancel hq]; exact hdm
private def IndAbsClearLoopOut (P : Prog) (fn : FnInfo) (st sz : Nat)
    (sP t0 t1 t2 t3 t4 t5 tZ : Slot) (pEnd : UInt64)
    (pcC : USize) (hiC memC memEnd : ByteArray) : Prop :=
  ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + (st + 10) ∧
    LocalSteps P pcC hiC memC pcEnd hiEnd memEnd ∧ hiEnd.size = sz ∧ getSlotD hiEnd sP = pEnd ∧
    (∀ s : Slot, s ≠ sP → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 → s ≠ t4 → s ≠ t5 → s ≠ tZ →
      getSlotD hiEnd s = getSlotD hiC s)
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
  show IndLocalOut P fn liveIn pc hi hi' mem mem' nextOff
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  exact checkIndI32AbsClearAt_spec hchk fun sP sEnd sVb t0 t1 t2 t3 t4 t5 tZ a3 b3 a5 b5 a9 b9
      backPc hst10 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hmVb hmEnd hXor3 hcond hdEq => by
    rw [hdEq] at hpc hexec; dsimp only [indAbsClearCond] at hcond
    exact ba4 hcond fun hPcs hBds hDisj hDead =>
      ba2 hPcs fun hBackEq hExSz =>
      ba2 hBds fun hCore hTemps =>
      allLt3 hCore fun hPLt hEndLt hVbLt =>
      allLt7 hTemps fun ht0Lt ht1Lt ht2Lt ht3Lt ht4Lt ht5Lt htZLt =>
      ba2 hDisj fun hD1 hTNotIn =>
      baNe6 hD1 fun hPEnd hPVb _ ht21 ht32 htZ5 =>
      all7 hTNotIn fun ht0N ht1N ht2N ht3N ht4N ht5N htZN =>
      allNotIn3 ht0N fun ht0P ht0E ht0V => allNotIn3 ht1N fun ht1P ht1E ht1V =>
      allNotIn3 ht2N fun ht2P ht2E ht2V => allNotIn3 ht3N fun ht3P ht3E ht3V =>
      allNotIn3 ht4N fun ht4P ht4E ht4V => allNotIn3 ht5N fun ht5P ht5E ht5V =>
      allNotIn3 htZN fun htZP htZE htZV =>
      allDead7 hDead fun ht0D ht1D ht2D ht3D ht4D ht5D htZD => by
      have hBackEq := beq_iff_eq.mp hBackEq; have hExSz := beq_iff_eq.mp hExSz
      have hPEnd := bne_iff_ne.mp hPEnd
      have okP := indOk hns hPLt; have okEnd := indOk hns hEndLt; have okVb := indOk hns hVbLt
      unfold execIndI32AbsClearHi at hexec; dsimp only at hexec
      rw [dite_eq_left hsz, dite_eq_left okP, dite_eq_left okEnd, dite_eq_left okVb] at hexec
      obtain ⟨hord, hexec⟩ := dite_ok_elim hexec; obtain ⟨hchkClr, hexec⟩ := dite_ok_elim hexec
      simp only [KernelLinOut.ok.injEq] at hexec; obtain ⟨rfl, rfl, rfl⟩ := hexec
      have hordP : getSlotD hi sP < getSlotD hi sEnd ∧ (getSlotD hi sEnd).toNat ≤ mem.size ∧
          ((getSlotD hi sEnd).toNat - (getSlotD hi sP).toNat) % 4 = 0 := by
        have hszNat := ind_nat_toUInt64_toNat hsz; rw [getSlotD_eq okP hhi, getSlotD_eq okEnd hhi]
        exact ba3 hord fun h1 h2 h3 =>
          have hlt := of_decide_eq_true h1
          have hend : (Frame.get hi sEnd okEnd hhi).toNat ≤ mem.size :=
            hszNat ▸ of_decide_eq_true h2
          have hsub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlt)
          have hm4 : ((Frame.get hi sEnd okEnd hhi).toNat - (Frame.get hi sP okP hhi).toNat) % 4 =
              0 := by
            have heq := congrArg UInt64.toNat (beq_iff_eq.mp h3)
            rw [UInt64.toNat_and, hsub] at heq
            change (((Frame.get hi sEnd okEnd hhi).toNat - (Frame.get hi sP okP hhi).toNat) &&&
              (2 ^ 2 - 1)) = 0 at heq
            rwa [Nat.and_two_pow_sub_one_eq_mod] at heq
          ⟨hlt, hend, hm4⟩
      have hloop : ∀ (n : Nat) (pcC : USize) (hiC memC : ByteArray)
          (hszC : memC.size = mem.size) (hhiSz : hiC.size = hi.size)
          (hpcC : pcC.toNat = fn.entry.toNat + st)
          (hEndC : getSlotD hiC sEnd = getSlotD hi sEnd)
          (hVbC : getSlotD hiC sVb = getSlotD hi sVb)
          (hltC : getSlotD hiC sP < getSlotD hi sEnd)
          (hmodC : ((getSlotD hi sEnd).toNat - (getSlotD hiC sP).toNat) % 4 = 0)
          (hn : (getSlotD hi sEnd).toNat - (getSlotD hiC sP).toNat = (n + 1) * 4)
          (hsafeC : indAbsClearSafe (getSlotD hi sEnd) (getSlotD hi sVb) (getSlotD hiC sP) memC),
          IndAbsClearLoopOut P fn st hi.size sP t0 t1 t2 t3 t4 t5 tZ (getSlotD hi sEnd) pcC hiC
            memC (indAbsClearExec (getSlotD hi sEnd) (getSlotD hi sVb) (getSlotD hiC sP) memC
              (hszC.symm ▸ hsz) (hszC.symm ▸ hordP.2.1) hmodC hsafeC) := by
        intro n; refine Nat.strongRecOn n fun n ih => by
          intro pcC hiC memC hszC hhiSz hpcC hEndC hVbC hltC hmodC hn hsafeC
          have hszM : memC.size < USize.size := hszC.symm ▸ hsz
          have hhiC : hiC.size < USize.size := hhiSz.symm ▸ hhi
          have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := hhiSz.symm ▸ hns
          obtain ⟨hq4_le, hsub4, hmod4⟩ := ind_sub_mul4_step hn
          have hqUsz : (getSlotD hiC sP).toUSize.toNat = (getSlotD hiC sP).toNat := by
            rw [UInt64.toNat_toUSize]
            exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hltC (Nat.le_of_lt
              (Nat.lt_of_le_of_lt hordP.2.1 hsz)))
          have hq4 : (getSlotD hiC sP).toUSize.toNat + 3 < memC.size := by
            rw [hqUsz, hszC]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _)
              (Nat.le_trans hq4_le hordP.2.1)
          let raw := ld4 memC (getSlotD hiC sP).toUSize hq4 hszM
          let lit := indSext32 raw; let sign := indAshr63 lit
          let pa := getSlotD hi sVb + ((lit ^^^ sign) - sign)
          have h1 : indAddr1Ok memC.size.toUInt64 pa = true :=
            indAbsClearSafe_ok hszM (hszC.symm ▸ hordP.2.1) hltC hmodC hq4 hsafeC
          obtain ⟨st0, hpc1⟩ := ind_step_ld4 hwf hcode hs0 hpcC (ind_lt_add hst10 (by decide))
            hszM hhiC (slotOk_of_lt hnsC ht0Lt) (slotOk_of_lt hnsC hPLt) hq4
          obtain ⟨hi1, hsz1, hst1, hg1⟩ := ind_init_set hhiSz st0
          obtain ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
          obtain ⟨st1, hpc2⟩ := ind_step_sext hwf hcode hs1 hpc1 (ind_lt_add1 hst10 (by decide))
            hszM hhi1 (slotOk_of_lt hns1 ht1Lt) (slotOk_of_lt hns1 ht0Lt)
          rw [ind_get_same hg1, ind_sext32_eq] at st1
          obtain ⟨hi2, hsz2, hhi2, hns2, hst2, hg2⟩ := ind_chain_m hst1 hsz1 hhi hns st1
          obtain ⟨st2, hpc3⟩ := ind_step_ashrI63 hwf hcode hs2 hpc2 (ind_lt_add1 hst10 (by decide))
            hszM hhi2 (slotOk_of_lt hns2 ht2Lt) (slotOk_of_lt hns2 ht1Lt)
          rw [ind_get_same hg2] at st2
          obtain ⟨hi3, hsz3, hhi3, hns3, hst3, hg3⟩ := ind_chain_m hst2 hsz2 hhi hns st2
          have ok1_3 := slotOk_of_lt hns3 ht1Lt; have ok2_3 := slotOk_of_lt hns3 ht2Lt
          have okA3 : Frame.SlotOk hi3 a3 := by
            rcases hXor3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have okB3 : Frame.SlotOk hi3 b3 := by
            rcases hXor3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          obtain ⟨st3, hpc4⟩ := ind_step_xor hwf hcode hs3 hpc3 (ind_lt_add1 hst10 (by decide))
            hszM hhi3 (slotOk_of_lt hns3 ht3Lt) okA3 okB3
          have h3_1 : getSlotD hi3 t1 = lit := (ind_get_ne hg3 ht21.symm).trans (ind_get_same hg2)
          have h3_2 : getSlotD hi3 t2 = sign := ind_get_same hg3
          have hXor3V : getSlotD hi3 a3 ^^^ getSlotD hi3 b3 = lit ^^^ sign := by
            rcases hXor3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [h3_1, h3_2]
            · rw [h3_1, h3_2, UInt64.xor_comm]
          rw [hXor3V] at st3
          obtain ⟨hi4, hsz4, hhi4, hns4, hst4, hg4⟩ := ind_chain_m hst3 hsz3 hhi hns st3
          obtain ⟨st4, hpc5⟩ := ind_step_subM hwf hcode hs4 hpc4 (ind_lt_add1 hst10 (by decide))
            hszM hhi4 (slotOk_of_lt hns4 ht4Lt) (slotOk_of_lt hns4 ht3Lt)
            (slotOk_of_lt hns4 ht2Lt)
          have h4_2 : getSlotD hi4 t2 = sign := (ind_get_ne hg4 ht32.symm).trans h3_2
          rw [ind_get_same hg4, h4_2] at st4
          obtain ⟨hi5, hsz5, hhi5, hns5, hst5, hg5⟩ := ind_chain_m hst4 hsz4 hhi hns st4
          have ok4_5 := slotOk_of_lt hns5 ht4Lt; have okVb_5 := slotOk_of_lt hns5 hVbLt
          have okA5 : Frame.SlotOk hi5 a5 := by
            rcases indCommArg?_spec hmVb with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          have okB5 : Frame.SlotOk hi5 b5 := by
            rcases indCommArg?_spec hmVb with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          obtain ⟨st5, hpc6⟩ := ind_step_addM hwf hcode hs5 hpc5 (ind_lt_add1 hst10 (by decide))
            hszM hhi5 (slotOk_of_lt hns5 ht5Lt) okA5 okB5
          have h5Vb : getSlotD hi5 sVb = getSlotD hi sVb :=
            (ind_get_ne hg5 ht4V).trans ((ind_get_ne hg4 ht3V).trans ((ind_get_ne hg3 ht2V).trans
              ((ind_get_ne hg2 ht1V).trans ((ind_get_ne hg1 ht0V).trans hVbC))))
          have hAdd5V : getSlotD hi5 a5 + getSlotD hi5 b5 = pa := by
            rcases indCommArg?_spec hmVb with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · rw [ind_get_same hg5, h5Vb, UInt64.add_comm]
            · rw [ind_get_same hg5, h5Vb]
          rw [hAdd5V] at st5
          obtain ⟨hi6, hsz6, hhi6, hns6, hst6, hg6⟩ := ind_chain_m hst5 hsz5 hhi hns st5
          obtain ⟨st6, hpc7⟩ := ind_step_movI hwf hcode hs6 hpc6 (ind_lt_add1 hst10 (by decide))
            hszM hhi6 (slotOk_of_lt hns6 htZLt)
          obtain ⟨hi7, hsz7, hhi7, hns7, hst7, hg7⟩ := ind_chain_m hst6 hsz6 hhi hns st6
          have h7_5 : getSlotD hi7 t5 = pa := (ind_get_ne hg7 htZ5.symm).trans (ind_get_same hg6)
          have h7_Z : getSlotD hi7 tZ = 0 := ind_get_same hg7
          have hfit7 : (getSlotD hi7 t5).toUSize.toNat < memC.size := by
            rw [h7_5]; exact indAddr1Ok_lt hszM h1
          obtain ⟨st7, hpc8⟩ := ind_step_st1 hwf hcode hs7 hpc7 (ind_lt_add1 hst10 (by decide))
            hszM hhi7 (slotOk_of_lt hns7 htZLt) (slotOk_of_lt hns7 ht5Lt) hfit7
          let mem1 := FastInterp.st1 memC pa.toUSize 0 (indAddr1Ok_lt hszM h1)
          have hmem1Sz : mem1.size = mem.size := (Array.size_uset _).trans hszC
          have hszM1 : mem1.size < USize.size := hmem1Sz.symm ▸ hsz; rw [h7_Z,
            st1_off_congr (congrArg UInt64.toUSize h7_5) hfit7 (indAddr1Ok_lt hszM h1)] at st7
          have hpres7 : ∀ s : Slot, s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 → s ≠ t4 → s ≠ t5 →
              s ≠ tZ → getSlotD hi7 s = getSlotD hiC s := fun s h0 h1' h2 h3 h4 h5 hZ =>
            (ind_get_ne hg7 hZ).trans ((ind_get_ne hg6 h5).trans ((ind_get_ne hg5 h4).trans
              ((ind_get_ne hg4 h3).trans ((ind_get_ne hg3 h2).trans ((ind_get_ne hg2 h1').trans
                (ind_get_ne hg1 h0))))))
          obtain ⟨st8, hpc9⟩ := ind_step_addI hwf hcode hs8 hpc8 (ind_lt_add1 hst10 (by decide))
            hszM1 hhi7 (slotOk_of_lt hns7 hPLt) (slotOk_of_lt hns7 hPLt)
          rw [hpres7 sP ht0P ht1P ht2P ht3P ht4P ht5P htZP, ind_u64_and_allOnes] at st8
          obtain ⟨hi8, hsz8, hst8, hg8⟩ := ind_init_set hsz7 st8
          obtain ⟨hhi8, hns8⟩ := indMeta hsz8 hhi hns
          have okP_8 := slotOk_of_lt hns8 hPLt; have okEnd_8 := slotOk_of_lt hns8 hEndLt
          have okA9 : Frame.SlotOk hi8 a9 := by
            rcases indCommArg?_spec hmEnd with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          have okB9 : Frame.SlotOk hi8 b9 := by
            rcases indCommArg?_spec hmEnd with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          obtain ⟨st9, hpc10⟩ := ind_step_jne hwf hcode hs9 hpc9 (ind_lt_add1 hst10 (by decide))
            hszM1 hhi8 okA9 okB9
          have h8P : getSlotD hi8 sP = getSlotD hiC sP + 4 := ind_get_same hg8
          have h8End : getSlotD hi8 sEnd = getSlotD hi sEnd :=
            (ind_get_ne hg8 hPEnd.symm).trans
              ((hpres7 sEnd ht0E ht1E ht2E ht3E ht4E ht5E htZE).trans hEndC)
          have hstep4 : (getSlotD hiC sP + 4).toNat = (getSlotD hiC sP).toNat + 4 := by
            rw [UInt64.toNat_add, show (4 : UInt64).toNat = 4 from rfl]
            exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hq4_le (getSlotD hi sEnd).toNat_lt)
          have h09 : LocalSteps P pcC hiC memC
              (if getSlotD hi8 a9 != getSlotD hi8 b9 then backPc.toUSize
               else pcC + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi8 mem1 :=
            ((hst7.trans st7).trans hst8).trans st9
          cases n with
          | zero =>
            have heqEnd : getSlotD hiC sP + 4 = getSlotD hi sEnd :=
              UInt64.toNat_inj.mp (hstep4.trans (Nat.le_antisymm hq4_le
                (Nat.sub_eq_zero_iff_le.mp hsub4)))
            have hjneF : (getSlotD hi8 a9 != getSlotD hi8 b9) = false := by
              rcases indCommArg?_spec hmEnd with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
                simp [h8P, h8End, heqEnd]
            rw [hjneF] at h09; rw [ite_eq_right Bool.false_ne_true] at h09
            have hsafeEnd : indAbsClearSafe (getSlotD hi sEnd) (getSlotD hi sVb)
                (getSlotD hi sEnd) mem1 :=
              indAbsClearSafe_step_to hszM (hszC.symm ▸ hordP.2.1) hltC hmodC hq4 hsafeC h1
                heqEnd.symm rfl
            have hfin : indAbsClearExec (getSlotD hi sEnd) (getSlotD hi sVb) (getSlotD hiC sP) memC
                hszM (hszC.symm ▸ hordP.2.1) hmodC hsafeC = mem1 :=
              (indAbsClearExec_step hszM (hszC.symm ▸ hordP.2.1) hltC hmodC hq4 hsafeC h1
                hszM1 (hmem1Sz.symm ▸ hordP.2.1) (by simp) hsafeEnd heqEnd.symm rfl).trans
                (indAbsClearExec_base hszM1 (hmem1Sz.symm ▸ hordP.2.1) (by simp) hsafeEnd
                  (UInt64.lt_irrefl _))
            rw [hfin]; exact ⟨pcC + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, hi8, hpc10, h09,
              hsz8, h8P.trans heqEnd,
              fun s hP h0 h1' h2 h3 h4 h5 hZ =>
                (ind_get_ne hg8 hP).trans (hpres7 s h0 h1' h2 h3 h4 h5 hZ)⟩
          | succ m =>
            have hltNext : getSlotD hiC sP + 4 < getSlotD hi sEnd :=
              UInt64.lt_iff_toNat_lt.mpr (hstep4.symm ▸ Nat.lt_of_sub_pos
                (hsub4.symm ▸ Nat.mul_pos (Nat.succ_pos m) (by decide : 0 < 4)))
            have hneNext : getSlotD hiC sP + 4 ≠ getSlotD hi sEnd := fun heq =>
              UInt64.lt_irrefl _ (heq ▸ hltNext)
            have hjneT : (getSlotD hi8 a9 != getSlotD hi8 b9) = true := by
              rcases indCommArg?_spec hmEnd with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
              · simp [h8P, h8End, hneNext]
              · simp [h8P, h8End, hneNext.symm]
            rw [hjneT] at h09; rw [ite_eq_left rfl] at h09
            have h8Vb : getSlotD hi8 sVb = getSlotD hi sVb :=
              (ind_get_ne hg8 hPVb.symm).trans
                ((hpres7 sVb ht0V ht1V ht2V ht3V ht4V ht5V htZV).trans hVbC)
            have hsafe8 : indAbsClearSafe (getSlotD hi sEnd) (getSlotD hi sVb)
                (getSlotD hi8 sP) mem1 :=
              indAbsClearSafe_step_to hszM (hszC.symm ▸ hordP.2.1) hltC hmodC hq4 hsafeC h1
                h8P rfl
            have hsub8 : (getSlotD hi sEnd).toNat - (getSlotD hi8 sP).toNat = (m + 1) * 4 := by
              rw [h8P, hstep4]; exact hsub4
            have hmod8 : ((getSlotD hi sEnd).toNat - (getSlotD hi8 sP).toNat) % 4 = 0 := by
              rw [h8P, hstep4]; exact hmod4
            have hstepUnf : indAbsClearExec (getSlotD hi sEnd) (getSlotD hi sVb) (getSlotD hiC sP)
                memC hszM (hszC.symm ▸ hordP.2.1) hmodC hsafeC =
                indAbsClearExec (getSlotD hi sEnd) (getSlotD hi sVb) (getSlotD hi8 sP) mem1
                  hszM1 (hmem1Sz.symm ▸ hordP.2.1) hmod8 hsafe8 :=
              indAbsClearExec_step hszM (hszC.symm ▸ hordP.2.1) hltC hmodC hq4 hsafeC h1
                hszM1 (hmem1Sz.symm ▸ hordP.2.1) hmod8 hsafe8 h8P rfl
            obtain ⟨pcE, hiE, hpcE, hstRest, hszE, hPE, hPrE⟩ :=
              ih m (Nat.lt_succ_self m) backPc.toUSize hi8 mem1 hmem1Sz hsz8
                (by rw [UInt32.toNat_toUSize, hBackEq]) h8End h8Vb (h8P.symm ▸ hltNext)
                hmod8 hsub8 hsafe8
            rw [hstepUnf]; exact ⟨pcE, hiE, hpcE, h09.trans hstRest, hszE, hPE,
              fun s hP h0 h1' h2 h3 h4 h5 hZ =>
                (hPrE s hP h0 h1' h2 h3 h4 h5 hZ).trans
                  ((ind_get_ne hg8 hP).trans (hpres7 s h0 h1' h2 h3 h4 h5 hZ))⟩
      have hdiv := ind_sub_div4_init hordP.1 hordP.2.2
      have hOrdEnd : (Frame.get hi sEnd okEnd hhi).toNat ≤ mem.size := by
        rw [← getSlotD_eq okEnd hhi]; exact hordP.2.1
      have hOrdMod : ((Frame.get hi sEnd okEnd hhi).toNat - (Frame.get hi sP okP hhi).toNat) % 4 =
          0 := by rw [← getSlotD_eq okEnd hhi, ← getSlotD_eq okP hhi]; exact hordP.2.2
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
      rw [hexEq]; obtain ⟨pcE, hiE, hpcE, hstE, hszE, hPE, hPrE⟩ :=
        hloop _ pc hi mem rfl rfl hpc rfl rfl hordP.1 hordP.2.2 hdiv hsafeInit'
      let hiOut := Frame.set hi sP (Frame.get hi sEnd okEnd hhi) okP hhi
      have hszOut : hiOut.size = hi.size := Frame.set_size ..; refine ⟨pcE, hiE, hpcE, hstE,
        ind_frameLiveAgree_of_getSlotD hExSz (hszE.symm ▸ hns) (hszE.symm ▸ hhi)
          (hszOut.symm ▸ hns) (hszOut.symm ▸ hhi) fun s _ hlv => ?_⟩
      by_cases hP : s = sP
      · subst hP; rw [hPE, getSlotD_eq okEnd hhi, getSlotD_set_same okP hhi]
      · rw [getSlotD_set_ne okP hhi hP]
        have neD : ∀ t : Slot, (liveIn.getD (st + 10) #[]).getD t.toNat false = false → s ≠ t :=
          fun t ht heq => by subst heq; rw [ht] at hlv; cases hlv
        exact hPrE s hP (neD t0 ht0D) (neD t1 ht1D) (neD t2 ht2D) (neD t3 ht3D)
          (neD t4 ht4D) (neD t5 ht5D) (neD tZ htZD)

/-! ## 4b. Watch-Copy Memory Helpers -/
public theorem ind_usize_one : (1 : USize).toNat = 1 := by
  change (USize.ofNat 1).toNat = 1
  rw [USize.toNat_ofNat', ← USize.size_eq_two_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 32) USize.le_size)]
public theorem ind_usize_four : (4 : USize).toNat = 4 := by
  change (USize.ofNat 4).toNat = 4
  rw [USize.toNat_ofNat', ← USize.size_eq_two_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 32) USize.le_size)]
private theorem ind_usize_rem_sub1 {rem : USize} (h0 : ¬ (rem == 0) = true) :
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
  have hdisj : ∀ (b : UInt8) (s n k : Nat), k < 8 → n + k < 32 → (s + 8 ≤ n ∨ n + 8 ≤ s) →
      ((b.toNat <<< s) % 2 ^ 32).testBit (n + k) = false := fun b s n k hk hn hsep => by
    rw [Nat.testBit_mod_two_pow, decide_eq_true hn, Bool.true_and, Nat.testBit_shiftLeft]
    rcases hsep with hlo | hhi
    · have hle := Nat.le_trans hlo (Nat.le_add_right n k)
      rw [decide_eq_true (Nat.le_trans (Nat.le_add_right s 8) hle), Bool.true_and]
      exact hbLt b _ (Nat.le_sub_of_add_le (Nat.add_comm 8 s ▸ hle))
    · rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk n) hhi)),
        Bool.false_and]
  have hsame : ∀ (b : UInt8) (n k : Nat), n + k < 32 →
      ((b.toNat <<< n) % 2 ^ 32).testBit (n + k) = b.toNat.testBit k := fun b n k hn => by
    rw [Nat.testBit_mod_two_pow, decide_eq_true hn, Bool.true_and, Nat.testBit_shiftLeft,
      decide_eq_true (Nat.le_add_right n k), Bool.true_and, Nat.add_sub_cancel_left]
  have go : ∀ (n : Nat) (b : UInt8), (n < 25) →
      (∀ k, k < 8 → (b0.toNat.testBit (n + k) || ((b1.toNat <<< 8) % 2 ^ 32).testBit (n + k) ||
        ((b2.toNat <<< 16) % 2 ^ 32).testBit (n + k) ||
        ((b3.toNat <<< 24) % 2 ^ 32).testBit (n + k)) = b.toNat.testBit k) →
      ((b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) >>>
        UInt32.ofNat n).toUInt8 = b := fun n b hn hEq => by
    apply UInt8.toNat.inj; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 8
    · have hmod : (UInt32.ofNat n).toNat % 32 = n := by
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide)),
          Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]
      rw [UInt32.toNat_toUInt8, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and,
        UInt32.toNat_shiftRight, hmod, Nat.testBit_shiftRight, UInt32.toNat_or, UInt32.toNat_or,
        UInt32.toNat_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, UInt32.toNat_shiftLeft,
        UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32,
        UInt8.toNat_toUInt32, UInt8.toNat_toUInt32, show (8 : UInt32).toNat % 32 = 8 from rfl,
        show (16 : UInt32).toNat % 32 = 16 from rfl, show (24 : UInt32).toNat % 32 = 24 from rfl]
      exact hEq k hk
    · rw [hbLt _ k (Nat.le_of_not_lt hk), hbLt _ k (Nat.le_of_not_lt hk)]
  refine ⟨go 0 b0 (by decide) fun k hk => ?_, go 8 b1 (by decide) fun k hk => ?_,
    go 16 b2 (by decide) fun k hk => ?_, go 24 b3 (by decide) fun k hk => ?_⟩
  · have hlt : 0 + k < 32 := Nat.lt_trans (Nat.add_lt_add_left hk 0) (by decide)
    rw [hdisj b1 8 0 k hk hlt (Or.inr (by decide)), hdisj b2 16 0 k hk hlt (Or.inr (by decide)),
      hdisj b3 24 0 k hk hlt (Or.inr (by decide)), Nat.zero_add]; simp
  · have hlt := Nat.lt_trans (Nat.add_lt_add_left hk 8) (by decide : 16 < 32)
    rw [hbLt b0 _ (Nat.le_add_right 8 k), hsame b1 8 k hlt,
      hdisj b2 16 8 k hk hlt (Or.inr (by decide)), hdisj b3 24 8 k hk hlt (Or.inr (by decide))]
    simp
  · have hlt := Nat.lt_trans (Nat.add_lt_add_left hk 16) (by decide : 24 < 32)
    rw [hbLt b0 _ (Nat.le_trans (by decide : 8 ≤ 16) (Nat.le_add_right 16 k)),
      hdisj b1 8 16 k hk hlt (Or.inl (by decide)), hsame b2 16 k hlt,
      hdisj b3 24 16 k hk hlt (Or.inr (by decide))]; simp
  · have hlt := Nat.add_lt_add_left hk 24
    rw [hbLt b0 _ (Nat.le_trans (by decide : 8 ≤ 24) (Nat.le_add_right 24 k)),
      hdisj b1 8 24 k hk hlt (Or.inl (by decide)),
      hdisj b2 16 24 k hk hlt (Or.inl (by decide)), hsame b3 24 k hlt]; simp
private theorem ind_le4_of_lt3 {a b : Nat} (h : a + 3 < b) : a + 4 ≤ b := h
private theorem ind_lt_of_add3 {a b k : Nat} (h : a + 3 < b) (hk : k ≤ 3) : a + k < b :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hk a) h
private theorem ind_range4_cases {off i : Nat} (h : off ≤ i ∧ i < off + 4) :
    i = off ∨ i = off + 1 ∨ i = off + 2 ∨ i = off + 3 := by
  have hd : i - off < 4 := Nat.sub_lt_left_of_lt_add h.1 h.2
  have heq : off + (i - off) = i := Nat.add_sub_of_le h.1
  match hk : i - off with
  | 0 => left; rw [← heq, hk, Nat.add_zero]
  | 1 => right; left; rw [← heq, hk]
  | 2 => right; right; left; rw [← heq, hk]
  | 3 => right; right; right; rw [← heq, hk]
  | n + 4 => rw [hk] at hd; exact absurd hd (Nat.not_lt_of_ge (Nat.le_add_left 4 n))
public theorem st4_ld4_self (mem : ByteArray) (off : USize) (h4 : off.toNat + 3 < mem.size)
    (hsz : mem.size < USize.size) : st4 mem off (ld4 mem off h4 hsz) h4 hsz = mem := by
  unfold st4 ld4; have hle4 : off.toNat + 4 ≤ mem.size := ind_le4_of_lt3 h4
  have hu32 : (mem.ugetUInt32LE off hle4).toUInt64.toUInt32 =
      mem.ugetUInt32LE off hle4 := UInt32.toNat.inj (by
        rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt (UInt32.toNat_lt _)])
  rw [hu32]; apply ByteArray.ext; apply Array.ext
  · exact ByteArray.size_usetUInt32LE mem off _ hle4
  intro i hi1 hi2
  change (mem.usetUInt32LE off (mem.ugetUInt32LE off hle4) hle4)[i]'hi1 = mem[i]'hi2
  rw [ByteArray.getElem_usetUInt32LE]
  by_cases hrg : off.toNat ≤ i ∧ i < off.toNat + 4
  · rw [ite_eq_left hrg, ByteArray.ugetUInt32LE_eq_bytes mem off hle4]
    have hpack := u32_pack4_byte
      (mem[off.toNat]'(Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) h4))
      (mem[off.toNat + 1]'(ind_lt_of_add3 h4 (by decide)))
      (mem[off.toNat + 2]'(ind_lt_of_add3 h4 (by decide)))
      (mem[off.toNat + 3]'h4)
    rcases ind_range4_cases hrg with rfl | rfl | rfl | rfl
    · simpa [Nat.sub_self] using hpack.1
    · simpa [Nat.add_sub_cancel_left] using hpack.2.1
    · simpa [Nat.add_sub_cancel_left] using hpack.2.2.1
    · simpa [Nat.add_sub_cancel_left] using hpack.2.2.2
  · rw [ite_eq_right hrg]
private theorem ind_fit4_head {off rem sz : Nat} (hpos : 0 < rem) (hfit : off + rem * 4 ≤ sz) :
    off + 3 < sz :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) off)
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left 4 hpos) off) hfit)
private theorem ind_fit4_tail {off rem sz : Nat} (hpos : 0 < rem) (hfit : off + rem * 4 ≤ sz) :
    off + 4 + (rem - 1) * 4 ≤ sz := by
  have h1 : 4 + (rem - 1) * 4 = rem * 4 := by
    rw [← Nat.one_mul 4, ← Nat.add_mul, Nat.add_comm 1, Nat.sub_add_cancel hpos]
  rw [Nat.add_assoc, h1]; exact hfit
private theorem ind_fit4_prefix {off rem sz : Nat} (hfit : off + (rem + 1) * 4 ≤ sz) :
    off + rem * 4 ≤ sz :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 4 (Nat.le_succ rem)) off) hfit
private theorem ind_fit4_last {off rem sz : Nat} (hfit : off + (rem + 1) * 4 ≤ sz) :
    off + rem * 4 + 3 < sz := by
  rw [Nat.succ_mul, ← Nat.add_assoc] at hfit
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) hfit
private theorem ind_usize_add4_toNat {off rem sz : Nat} {u : USize}
    (hu : u.toNat = off) (hpos : 0 < rem) (hfit : off + rem * 4 ≤ sz) (hsz : sz < USize.size) :
    (u + 4).toNat = off + 4 := by
  rw [USize.toNat_add, hu, ind_usize_four, ← USize.size_eq_two_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left 4 hpos) off) hfit) hsz)
public theorem indWatchCopyLoop_size (dstOff srcOff rem : USize) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfitD : dstOff.toNat + rem.toNat * 4 ≤ mem.size)
    (hfitS : srcOff.toNat + rem.toNat * 4 ≤ mem.size) :
    (indWatchCopyLoop dstOff srcOff rem mem hsz hfitD hfitS).size = mem.size := by
  unfold indWatchCopyLoop
  by_cases h0 : (rem == 0) = true
  · rw [dite_eq_left h0]
  · rw [dite_eq_right h0]; have ⟨hpos, _⟩ := ind_usize_rem_sub1 h0
    have hms : (st4 mem dstOff (ld4 mem srcOff (ind_fit4_head hpos hfitS) hsz)
        (ind_fit4_head hpos hfitD) hsz).size = mem.size := by
      unfold st4; exact ByteArray.size_usetUInt32LE ..
    exact (indWatchCopyLoop_size _ _ _ _ _ _ _).trans hms
termination_by rem.toNat
decreasing_by
  have ⟨hpos, hsub⟩ := ind_usize_rem_sub1 h0; rw [hsub]; exact Nat.sub_lt hpos Nat.one_pos
public theorem indWatchCopyLoop_append1 (dstOff srcOff rem : USize) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfitD : dstOff.toNat + (rem.toNat + 1) * 4 ≤ mem.size)
    (hfitS : srcOff.toNat + (rem.toNat + 1) * 4 ≤ mem.size) (hlt : dstOff.toNat < srcOff.toNat)
    (hrem1 : (rem + 1).toNat = rem.toNat + 1)
    (hdEnd : (dstOff + rem * 4).toNat = dstOff.toNat + rem.toNat * 4)
    (hsEnd : (srcOff + rem * 4).toNat = srcOff.toNat + rem.toNat * 4) :
    let m1 := indWatchCopyLoop dstOff srcOff rem mem hsz
      (by exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 4 (Nat.le_succ rem.toNat))
        _) hfitD)
      (by exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 4 (Nat.le_succ rem.toNat))
        _) hfitS)
    have hsz1 : m1.size = mem.size := indWatchCopyLoop_size ..
    st4 m1 (dstOff + rem * 4)
      (ld4 mem (srcOff + rem * 4) (by
        rw [hsEnd]; rw [Nat.succ_mul, ← Nat.add_assoc] at hfitS
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) hfitS) hsz)
      (by
        rw [hdEnd, hsz1]; rw [Nat.succ_mul, ← Nat.add_assoc] at hfitD
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) hfitD) (hsz1 ▸ hsz) =
      indWatchCopyLoop dstOff srcOff (rem + 1) mem hsz (by rw [hrem1]; exact hfitD)
        (by rw [hrem1]; exact hfitS) := by
  have hne0 : ¬ (rem + 1 == 0) = true := fun h => by
    have h1 := congrArg USize.toNat (beq_iff_eq.mp h)
    rw [hrem1] at h1; exact Nat.succ_ne_zero _ h1
  have hsub1 : rem + 1 - 1 = rem := USize.toNat.inj (by
    rw [USize.toNat_sub_of_le _ _ (by
      rw [USize.le_iff_toNat_le, ind_usize_one, hrem1]; exact Nat.succ_pos _),
      hrem1, ind_usize_one, Nat.add_sub_cancel])
  by_cases h0 : (rem == 0) = true
  · have hrem0 : rem = 0 := beq_iff_eq.mp h0; subst hrem0; dsimp only
    conv => lhs; arg 1; unfold indWatchCopyLoop; simp only [beq_self_eq_true, ↓reduceDIte]
    conv => rhs; unfold indWatchCopyLoop; rw [dite_eq_right hne0]
    have hrem10 : ((0 : USize) + 1 - 1 == 0) = true := by rw [hsub1]; rfl
    have htail : ∀ m hsz' hD' hS',
        indWatchCopyLoop (dstOff + 4) (srcOff + 4) ((0 : USize) + 1 - 1) m hsz' hD' hS' = m := by
      intros; unfold indWatchCopyLoop; rw [dite_eq_left hrem10]
    rw [htail]; simp
  · dsimp only; have ⟨hpos, hsub⟩ := ind_usize_rem_sub1 h0
    have haddD := ind_usize_add4_toNat (u := dstOff) rfl hpos (ind_fit4_prefix hfitD) hsz
    have haddS := ind_usize_add4_toNat (u := srcOff) rfl hpos (ind_fit4_prefix hfitS) hsz
    let mem1 := st4 mem dstOff (ld4 mem srcOff (ind_fit4_head hpos (ind_fit4_prefix hfitS)) hsz)
      (ind_fit4_head hpos (ind_fit4_prefix hfitD)) hsz
    have hms : mem1.size = mem.size := by unfold mem1 st4; exact ByteArray.size_usetUInt32LE ..
    have hremEq : (rem - 1) + 1 = rem := USize.toNat.inj (by
      rw [USize.toNat_add, hsub, ind_usize_one, ← USize.size_eq_two_pow,
        Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt (USize.toNat_lt_size rem)])
    have hmul1 : ((rem - 1) * 4).toNat = (rem.toNat - 1) * 4 := by
      rw [USize.toNat_mul, hsub, ind_usize_four, ← USize.size_eq_two_pow]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_left _ (dstOff.toNat + 4))
          (ind_fit4_tail hpos (ind_fit4_prefix hfitD))) hsz)
    have h4mul : 4 + (rem.toNat - 1) * 4 = rem.toNat * 4 := by
      rw [← Nat.one_mul 4, ← Nat.add_mul, Nat.add_comm 1, Nat.sub_add_cancel hpos]
    have hdAssoc : dstOff + 4 + (rem - 1) * 4 = dstOff + rem * 4 := USize.toNat.inj (by
      rw [USize.toNat_add, haddD, hmul1, ← USize.size_eq_two_pow, Nat.add_assoc, h4mul,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ind_fit4_prefix hfitD) hsz), hdEnd])
    have hsAssoc : srcOff + 4 + (rem - 1) * 4 = srcOff + rem * 4 := USize.toNat.inj (by
      rw [USize.toNat_add, haddS, hmul1, ← USize.size_eq_two_pow, Nat.add_assoc, h4mul,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ind_fit4_prefix hfitS) hsz), hsEnd])
    have hsLast : (srcOff + rem * 4).toNat + 3 < mem.size := hsEnd.symm ▸ ind_fit4_last hfitS
    have hld1 : ld4 mem1 (srcOff + 4 + (rem - 1) * 4) (hms.symm ▸ hsAssoc.symm ▸ hsLast)
          (hms ▸ hsz) = ld4 mem (srcOff + rem * 4) hsLast hsz := by
      have hb : ∀ j (hj : j < 4),
          mem1[(srcOff + 4 + (rem - 1) * 4).toNat + j]'(hms.symm ▸ hsAssoc.symm ▸
            ind_lt_of_add3 hsLast (Nat.le_of_lt_succ hj)) =
          mem[(srcOff + rem * 4).toNat + j]'(ind_lt_of_add3 hsLast (Nat.le_of_lt_succ hj)) :=
        fun j _ => by
        unfold mem1 st4; rw [ByteArray.getElem_usetUInt32LE]
        have hnot : ¬ (dstOff.toNat ≤ (srcOff + 4 + (rem - 1) * 4).toNat + j ∧
            (srcOff + 4 + (rem - 1) * 4).toNat + j < dstOff.toNat + 4) := fun h =>
          Nat.not_lt_of_ge (by
            rw [hsAssoc, hsEnd]
            exact Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hlt) 4)
              (Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left 4 hpos) srcOff.toNat)
                (Nat.le_add_right _ j))) h.2
        rw [ite_eq_right hnot]
        have hge : ∀ {a b : Nat} (_ : a = b) (ha : a < mem.size) (hb : b < mem.size),
            mem[a]'ha = mem[b]'hb := by rintro _ _ rfl _ _; rfl
        exact hge (congrArg (fun x : USize => x.toNat + j) hsAssoc) _ _
      unfold ld4; congr 1; rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes]
      have h0b := hb 0 (by decide); simp only [Nat.add_zero] at h0b
      rw [h0b, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
    have hrec := indWatchCopyLoop_append1 (dstOff + 4) (srcOff + 4) (rem - 1) mem1 (hms ▸ hsz)
      (by rw [haddD, hsub, Nat.sub_add_cancel hpos, hms]
          exact ind_fit4_tail (Nat.succ_pos _) hfitD)
      (by rw [haddS, hsub, Nat.sub_add_cancel hpos, hms]
          exact ind_fit4_tail (Nat.succ_pos _) hfitS)
      (by rw [haddD, haddS]; exact Nat.add_lt_add_right hlt 4)
      (by rw [hremEq, hsub, Nat.sub_add_cancel hpos])
      (by rw [hdAssoc, hdEnd, haddD, hsub, Nat.add_assoc, h4mul])
      (by rw [hsAssoc, hsEnd, haddS, hsub, Nat.add_assoc, h4mul])
    dsimp only at hrec; conv => rhs; unfold indWatchCopyLoop; rw [dite_eq_right hne0]
    have hrhsEq : indWatchCopyLoop (dstOff + 4) (srcOff + 4) (rem + 1 - 1) mem1 (hms ▸ hsz)
        (by rw [hsub1, haddD, hms]; exact ind_fit4_tail (Nat.succ_pos _) hfitD)
        (by rw [hsub1, haddS, hms]; exact ind_fit4_tail (Nat.succ_pos _) hfitS) =
        indWatchCopyLoop (dstOff + 4) (srcOff + 4) ((rem - 1) + 1) mem1 (hms ▸ hsz)
        (by rw [hremEq, haddD, hms]; exact ind_fit4_tail (Nat.succ_pos _) hfitD)
        (by rw [hremEq, haddS, hms]; exact ind_fit4_tail (Nat.succ_pos _) hfitS) := by
      generalize hsub1 = h1'; generalize hremEq = h2'
      revert h1' h2'; rw [hsub1, hremEq]; intros; rfl
    rw [hrhsEq, ← hrec]; conv => lhs; arg 1; unfold indWatchCopyLoop; rw [dite_eq_right h0]
    rw [← hld1]; exact st4_off_congr hdAssoc.symm _ _
termination_by rem.toNat
decreasing_by
  have ⟨hpos, hsub⟩ := ind_usize_rem_sub1 h0; rw [hsub]; exact Nat.sub_lt hpos Nat.one_pos
public theorem checkIndI32AbsScanAt_watchSkip_none {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndI32AbsScanDesc}
    (h : checkIndI32AbsScanAt fn slice liveIn st = some d) : d.watchSkip? = none :=
  checkIndI32AbsScanAt_spec h fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ hd => by rw [hd]

end LeanQbe.T.FastInterp
