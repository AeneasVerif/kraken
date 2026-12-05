/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.SlotAllocWfLemmas
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.FuseLiveLemmas

/-!
# Soundness Proofs for Bytecode Slot Allocation (`LeanQbe.T.FastInterp.SlotAllocLemmas`)

Total-correctness soundness (`<= std3`, zero `sorry`) for `FastInterp.slotAlloc`:
* Re-exports `slotAlloc_wf`, `slotAlloc_closed` (via `SlotAllocWfLemmas`).
* `checkFnSlotAlloc_sound`: lockstep / stutter simulation relating `AVM.step` on `P` and
  `slotAlloc P` on live slots (`∀ v ∈ liveIn[pc], frame'[cmap[pc][v]] = frame[v]`),
  skipping eliminated identity `.mov`/`.zext` instructions with `0` steps on `slotAlloc P`.
* `slotAlloc_avm_sim`, `slotAlloc_fn_spec`, `slotAlloc_findFn`, `slotAlloc_entryInfo`,
  `slotAllocWith_entryInfo`.
* `VerifiedProg.slotAlloc`, `Verified6.slotAllocWith`, and `Verified6.slotAlloc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## 1. Live-Slot Frame Relation (`SlotFrameRel`), Stack/State Invariants, and Helpers -/

/-- Live-slot frame simulation invariant: every live virtual slot `v` in `f` matches its
allocated physical slot `cmapRow[v]` in `f'`. -/
@[expose] public def SlotFrameRel (ns ns' : Nat) (row : Array Bool) (cmapRow : Array Slot)
    (f f' : List UInt64) : Prop :=
  f.length = ns ∧ f'.length = ns' ∧ row.size = ns ∧ cmapRow.size = ns ∧
    ∀ v, v < ns → row.getD v false = true →
      (cmapRow.getD v 0).toNat < ns' ∧ f.getD v 0 = f'.getD (cmapRow.getD v 0).toNat 0

/-- Call-stack simulation invariant for `slotAlloc`. -/
public inductive StackRel_S {P : Prog} (ctx : SlotAllocCtx P) :
    Nat → List AVM.SavedFrame → List AVM.SavedFrame → Prop where
  | nil {curRet : Nat} : StackRel_S ctx curRet [] []
  | cons {curRet idx : Nat} (hidx : idx < P.fns.size) {k : Nat}
      {sf sf' : AVM.SavedFrame} {rest rest' : List AVM.SavedFrame}
      (hk : k < (ctx.slice hidx).size)
      (hpc : sf.pc = P.fns[idx].entry.toNat + k)
      (hpc' : sf'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
      (hrc : sf.retCount = P.fns[idx].retCount.toNat)
      (hrc' : sf'.retCount = P.fns[idx].retCount.toNat)
      (hrb_le : sf.retBase.toNat + curRet ≤ P.fns[idx].numSlots.toNat)
      (hrb'_le : sf'.retBase.toNat + curRet ≤ (ctx.fn' hidx).numSlots.toNat)
      (hl1 : sf.frame.length = P.fns[idx].numSlots.toNat)
      (hl2 : sf'.frame.length = (ctx.fn' hidx).numSlots.toNat)
      (hfa : ∀ v, v < P.fns[idx].numSlots.toNat →
        ((ctx.liveIn hidx).getD k #[]).getD v false = true →
        let cv := ((ctx.cmap hidx).getD k #[]).getD v 0
        cv.toNat < (ctx.fn' hidx).numSlots.toNat ∧
        (if sf.retBase.toNat ≤ v ∧ v < sf.retBase.toNat + curRet then
          cv.toNat = sf'.retBase.toNat + (v - sf.retBase.toNat)
        else
          !(sf'.retBase.toNat ≤ cv.toNat ∧ cv.toNat < sf'.retBase.toNat + curRet) ∧
          sf.frame.getD v 0 = sf'.frame.getD cv.toNat 0))
      (hrest : StackRel_S ctx P.fns[idx].retCount.toNat rest rest') :
      StackRel_S ctx curRet (sf :: rest) (sf' :: rest')

/-- Full AVM state simulation invariant for `slotAlloc`. -/
@[expose] public def StateRel_S {P : Prog} (ctx : SlotAllocCtx P) (s s' : AVM.State) : Prop :=
  ∃ (idx : Nat) (hidx : idx < P.fns.size) (k : Nat),
    k < (ctx.slice hidx).size ∧
    s.pc = P.fns[idx].entry.toNat + k ∧
    s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0 ∧
    s.retCount = P.fns[idx].retCount.toNat ∧ s'.retCount = P.fns[idx].retCount.toNat ∧
    s.mem = s'.mem ∧
    SlotFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[]) s.frame s'.frame ∧
    StackRel_S ctx s.retCount s.stk s'.stk

private theorem slotFrameRel_get {ns ns' : Nat} {row : Array Bool} {cm : Array Slot}
    {f f' : List UInt64} (h : SlotFrameRel ns ns' row cm f f') {s : Slot}
    (hs : s.toNat < ns) (hl : row.getD s.toNat false = true) :
    AVM.frameGet f s = AVM.frameGet f' (cm.getD s.toNat 0) :=
  (h.2.2.2.2 s.toNat hs hl).2

private theorem frameSet_getD_eq {f : List UInt64} {d : Slot} (hd : d.toNat < f.length)
    (v : UInt64) : (AVM.frameSet f d v).getD d.toNat 0 = v := by
  simp [AVM.frameSet, List.getD_eq_getElem?_getD, hd]

private theorem frameSet_getD_ne (f : List UInt64) (d : Slot) (v : UInt64) {w : Nat}
    (hne : w ≠ d.toNat) : (AVM.frameSet f d v).getD w 0 = f.getD w 0 := by
  simp only [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set]
  rw [ite_eq_right_iff.mpr (fun heq => absurd heq.symm hne)]

private theorem slotFrameRel_readSlice {ns ns' : Nat} {row : Array Bool} {cm : Array Slot}
    {f f' : List UInt64} (h : SlotFrameRel ns ns' row cm f f') (base base' count : Nat)
    (hle : base + count ≤ ns) (hlive : rangeAll base count (fun u => row.getD u false) = true)
    (hmap : ∀ i, i < count → (cm.getD (base + i) 0).toNat = base' + i) :
    AVM.readSlice f base count = AVM.readSlice f' base' count := by
  induction count generalizing base base' with
  | zero => rfl
  | succ m ih =>
    simp only [rangeAll, Bool.and_eq_true] at hlive; simp only [AVM.readSlice]; congr 1
    · have h0 := hmap 0 (Nat.zero_lt_succ m); rw [Nat.add_zero, Nat.add_zero] at h0
      rw [← h0]; exact (h.2.2.2.2 base (by omega) hlive.1).2
    · refine ih (base + 1) (base' + 1) (by omega) hlive.2 fun i hi => ?_
      rw [show base + 1 + i = base + (i + 1) by omega, hmap (i + 1) (by omega)]; omega

private theorem readSlice_length (f : List UInt64) (base count : Nat) :
    (AVM.readSlice f base count).length = count := by
  induction count generalizing base with | zero => rfl | succ _ ih => simp [AVM.readSlice, ih]

private theorem initFrame_length' (ns : Nat) (args : List UInt64) :
    (AVM.initFrame ns args).length = ns := by
  simp only [AVM.initFrame, List.length_append, List.length_take, List.length_replicate]; omega

private theorem initFrame_getD_lt (ns : Nat) (args : List UInt64) {v : Nat} (hv : v < ns) :
    (AVM.initFrame ns args).getD v 0 = args.getD v 0 := by
  simp only [AVM.initFrame, List.getD_eq_getElem?_getD]
  by_cases hlt : v < args.length
  · rw [List.getElem?_append_left (by simp [List.length_take]; omega), List.getElem?_take_of_lt hv]
  · rw [List.getElem?_append_right (by simp [List.length_take]; omega),
      List.getElem?_eq_none (by omega : args.length ≤ v),
      List.getElem?_replicate_of_lt (by simp [List.length_take]; omega)]; rfl

private theorem writeSlice_length' (xs : List UInt64) (b : Nat) (ys : List UInt64) :
    (AVM.writeSlice xs b ys).length = xs.length := by
  induction ys generalizing xs b with | nil => rfl | cons _ _ ih => simp [AVM.writeSlice, ih]

private theorem writeSlice_getD_out' :
    ∀ (ys xs : List UInt64) (b u : Nat), (u < b ∨ b + ys.length ≤ u) →
      (AVM.writeSlice xs b ys).getD u 0 = xs.getD u 0
  | [], _, _, _, _ => rfl
  | y :: ys', xs, b, u, hout => by
    simp only [AVM.writeSlice, List.length_cons] at hout ⊢
    rw [writeSlice_getD_out' ys' (xs.set b y) (b + 1) u (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
    rw [ite_eq_right_iff.mpr (fun heq => absurd heq (by omega : b ≠ u))]

private theorem writeSlice_getD_in' :
    ∀ (ys xs : List UInt64) (b i : Nat), b + ys.length ≤ xs.length → (hi : i < ys.length) →
      (AVM.writeSlice xs b ys).getD (b + i) 0 = ys[i]'hi
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | y :: ys', xs, b, i, hle, hi => by
    simp only [AVM.writeSlice, List.length_cons] at hle hi ⊢
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      rw [writeSlice_getD_out' ys' (xs.set b y) (b + 1) b (Or.inl (by omega))]
      simp [List.getD_eq_getElem?_getD, show b < xs.length by omega]
    | succ i' =>
      rw [show b + (i' + 1) = (b + 1) + i' by omega]
      exact writeSlice_getD_in' ys' (xs.set b y) (b + 1) i'
        (by rw [List.length_set]; omega) (by omega)

private theorem checkSliceMap_spec {row : Array Slot} {base count : Nat} {base' : Slot}
    (h : checkSliceMap row base count base' = true) :
    ∀ i, i < count → (row.getD (base + i) 0).toNat = base'.toNat + i := by
  unfold checkSliceMap at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h0 | hall
  · intro i hi; omega
  · intro i hi
    exact beq_iff_eq.mp ((rangeAll_iff 0 count _).mp hall i (Nat.zero_le _) (by omega))

private theorem state_with_pc (s : AVM.State) {a : Nat} (b : Nat) {m : Mem 64} (h : a = b)
    (hm : s.mem = m) : { s with pc := a } = { s with pc := b, mem := m } := by
  cases s; dsimp only at hm; simp [h, hm]

private theorem state_with_pc_frame (s : AVM.State) {a : Nat} (b : Nat) {f1 f2 : List UInt64}
    (h : a = b) (hf : f1 = f2) :
    { s with pc := a, frame := f1 } = { s with pc := b, frame := f2 } := by
  cases s; simp [h, hf]

private theorem stateRel_next_set1 {P : Prog} (ctx : SlotAllocCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k t : Nat} {d : Descr}
    {sd0 d0 d1 retB : Slot} (val : UInt64) (ht : t < (ctx.slice hidx).size)
    (hrc : s.retCount = P.fns[idx].retCount.toNat) (hrc' : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfr : SlotFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[]) s.frame s'.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'.stk)
    (hsd0 : sd0.toNat < P.fns[idx].numSlots.toNat)
    (hd0 : d0.toNat < (ctx.fn' hidx).numSlots.toNat)
    (h0 : saDescrDef0? d = some sd0) (h1 : saDescrDef1? d = none)
    (hchk : saDescrCheckSuccMap P.fns P.fns[idx].numSlots.toNat ((ctx.cmap hidx).getD k #[])
      d0 d1 retB ((ctx.liveIn hidx).getD t #[]) ((ctx.cmap hidx).getD t #[]) d = true)
    (hlback : ∀ v, v < P.fns[idx].numSlots.toNat →
      ((ctx.liveIn hidx).getD t #[]).getD v false = true →
      saDescrIsDefSlot P.fns v d = false → ((ctx.liveIn hidx).getD k #[]).getD v false = true) :
    StateRel_S ctx
      { s with pc := P.fns[idx].entry.toNat + t, frame := AVM.frameSet s.frame sd0 val }
      { s' with pc := (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD t 0,
                frame := AVM.frameSet s'.frame d0 val } := by
  have ⟨_, hcsz, hclt⟩ := ctx.cmap_ok_at hidx ht
  refine ⟨idx, hidx, t, ht, rfl, rfl, hrc, hrc', hmem,
    ⟨by simpa [AVM.frameSet] using hfr.1, by simpa [AVM.frameSet] using hfr.2.1,
      ctx.liveRow_sz hidx ht, hcsz, fun v hv hr' => ⟨hclt v hv hr', ?_⟩⟩, hstk⟩
  have hall := (allBelow_iff _ _).mp hchk v hv
  simp only [hr', Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0, h1] at hall
  by_cases hvd : v = sd0.toNat
  · simp only [hvd, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hall
    rw [hvd, hall, frameSet_getD_eq (by rw [hfr.1]; exact hsd0),
      frameSet_getD_eq (by rw [hfr.2.1]; exact hd0)]
  · have hbf : (v == sd0.toNat) = false := beq_false_of_ne hvd
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne] at hall
    rw [hall.1, frameSet_getD_ne s.frame sd0 val hvd,
      frameSet_getD_ne s'.frame d0 val (fun heq => hall.2 (UInt16.toNat.inj heq))]
    exact (hfr.2.2.2.2 v hv (hlback v hv hr' (saDescrIsDefSlot_def1 h0 h1 hvd))).2

private theorem stateRel_next_set2 {P : Prog} (ctx : SlotAllocCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} {d : Descr}
    {sd0 sd1 d0 d1 retB : Slot} (r0 r1 : UInt64) (hk1 : k + 1 < (ctx.slice hidx).size)
    (hrc : s.retCount = P.fns[idx].retCount.toNat) (hrc' : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfr : SlotFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[]) s.frame s'.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'.stk)
    (hsd0 : sd0.toNat < P.fns[idx].numSlots.toNat) (hsd1 : sd1.toNat < P.fns[idx].numSlots.toNat)
    (hd0 : d0.toNat < (ctx.fn' hidx).numSlots.toNat)
    (hd1 : d1.toNat < (ctx.fn' hidx).numSlots.toNat)
    (hdist : if sd0 = sd1 then d0 = d1 else d0 ≠ d1)
    (h0 : saDescrDef0? d = some sd0) (h1 : saDescrDef1? d = some sd1)
    (hchk : saDescrCheckSuccMap P.fns P.fns[idx].numSlots.toNat ((ctx.cmap hidx).getD k #[])
      d0 d1 retB ((ctx.liveIn hidx).getD (k + 1) #[]) ((ctx.cmap hidx).getD (k + 1) #[]) d = true)
    (hlback : ∀ v, v < P.fns[idx].numSlots.toNat →
      ((ctx.liveIn hidx).getD (k + 1) #[]).getD v false = true →
      saDescrIsDefSlot P.fns v d = false → ((ctx.liveIn hidx).getD k #[]).getD v false = true) :
    StateRel_S ctx
      { s with pc := P.fns[idx].entry.toNat + (k + 1),
               frame := AVM.frameSet (AVM.frameSet s.frame sd0 r0) sd1 r1 }
      { s' with pc := (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD (k + 1) 0,
                frame := AVM.frameSet (AVM.frameSet s'.frame d0 r0) d1 r1 } := by
  have ⟨_, hcsz, hclt⟩ := ctx.cmap_ok_at hidx hk1
  refine ⟨idx, hidx, k + 1, hk1, rfl, rfl, hrc, hrc', hmem,
    ⟨by simp [AVM.frameSet, hfr.1], by simp [AVM.frameSet, hfr.2.1],
      ctx.liveRow_sz hidx hk1, hcsz, fun v hv hr' => ⟨hclt v hv hr', ?_⟩⟩, hstk⟩
  have hall := (allBelow_iff _ _).mp hchk v hv
  simp only [hr', Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0, h1] at hall
  by_cases hv1 : v = sd1.toNat
  · simp only [hv1, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hall
    rw [hv1, hall, frameSet_getD_eq (by simp [AVM.frameSet, hfr.1]; exact hsd1),
      frameSet_getD_eq (by simp [AVM.frameSet, hfr.2.1]; exact hd1)]
  · have hf1 : (v == sd1.toNat) = false := beq_false_of_ne hv1
    simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hall
    by_cases hv0 : v = sd0.toNat
    · simp only [hv0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hall
      have hne_d : d0 ≠ d1 := by
        simpa [show sd0 ≠ sd1 from fun h => hv1 (hv0.trans (congrArg UInt16.toNat h))] using hdist
      rw [hv0, hall, frameSet_getD_ne _ sd1 r1 (by rwa [← hv0]),
        frameSet_getD_eq (by rw [hfr.1]; exact hsd0),
        frameSet_getD_ne _ d1 r1 (fun heq => hne_d (UInt16.toNat.inj heq)),
        frameSet_getD_eq (by rw [hfr.2.1]; exact hd0)]
    · have hf0 : (v == sd0.toNat) = false := beq_false_of_ne hv0
      simp only [hf0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
        bne_iff_ne] at hall
      rw [hall.1.1, frameSet_getD_ne _ sd1 r1 hv1, frameSet_getD_ne _ sd0 r0 hv0,
        frameSet_getD_ne _ d1 r1 (fun heq => hall.2 (UInt16.toNat.inj heq)),
        frameSet_getD_ne _ d0 r0 (fun heq => hall.1.2 (UInt16.toNat.inj heq))]
      exact (hfr.2.2.2.2 v hv (hlback v hv hr' (saDescrIsDefSlot_def2 h0 h1 hv0 hv1))).2

private theorem stateRel_next_same {P : Prog} (ctx : SlotAllocCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k t : Nat} {d : Descr} {d0 d1 retB : Slot}
    (m1 : Mem 64) (ht : t < (ctx.slice hidx).size)
    (hrc : s.retCount = P.fns[idx].retCount.toNat) (hrc' : s'.retCount = P.fns[idx].retCount.toNat)
    (hfr : SlotFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[]) s.frame s'.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'.stk)
    (h0 : saDescrDef0? d = none) (hnc : ∀ fn a r, d ≠ .call fn a r)
    (hchk : saDescrCheckSuccMap P.fns P.fns[idx].numSlots.toNat ((ctx.cmap hidx).getD k #[])
      d0 d1 retB ((ctx.liveIn hidx).getD t #[]) ((ctx.cmap hidx).getD t #[]) d = true)
    (hlback : ∀ v, v < P.fns[idx].numSlots.toNat →
      ((ctx.liveIn hidx).getD t #[]).getD v false = true →
      saDescrIsDefSlot P.fns v d = false → ((ctx.liveIn hidx).getD k #[]).getD v false = true) :
    StateRel_S ctx
      { s with pc := P.fns[idx].entry.toNat + t, mem := m1 }
      { s' with pc := (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD t 0, mem := m1 } := by
  have ⟨h1, hdef⟩ := saDescrNoDef_props (fns := P.fns) h0 hnc
  have ⟨_, hcsz, hclt⟩ := ctx.cmap_ok_at hidx ht
  refine ⟨idx, hidx, t, ht, rfl, rfl, hrc, hrc', rfl,
    ⟨hfr.1, hfr.2.1, ctx.liveRow_sz hidx ht, hcsz, fun v hv hr' => ⟨hclt v hv hr', ?_⟩⟩, hstk⟩
  have hall := (allBelow_iff _ _).mp hchk v hv
  simp only [hr', Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0, h1] at hall
  have hcm_eq : ((ctx.cmap hidx).getD t #[]).getD v 0 = ((ctx.cmap hidx).getD k #[]).getD v 0 := by
    cases d <;> first | (exfalso; exact hnc _ _ _ rfl) | (simpa [beq_iff_eq] using hall)
  rw [hcm_eq]; exact (hfr.2.2.2.2 v hv (hlback v hv hr' (hdef v))).2

/-! ## 2. Single-Step Simulation (`step_kept_sim` and `checkFnSlotAlloc_sound`) -/

private theorem step_kept_call {P : Prog} (ctx : SlotAllocCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat}
    {fnIdx : UInt32} {argBase retBase argB retB d0 d1 : Slot}
    (hk1 : k + 1 < (ctx.slice hidx).size)
    (hpm1 : (ctx.b hidx).pcMap.getD (k + 1) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'.mem)
    (hfr : SlotFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[]) s.frame s'.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'.stk)
    (hdwf : saDescrSlotWf P.fns P.fns[idx] (.call fnIdx argBase retBase) = true)
    (hdwf' : saDescrSlotWf P.fns { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
      (.call fnIdx argB retB) = true)
    (huse : saDescrForEachUse P.fns P.fns[idx]
      (fun u => ((ctx.liveIn hidx).getD k #[]).getD u false)
      (.call fnIdx argBase retBase) = true)
    (hextra : saDescrExtra P.fns P.fns[idx] ((ctx.cmap hidx).getD k #[]) d0 d1 argB 0
      (.call fnIdx argBase retBase) = true)
    (hchk : saDescrCheckSuccMap P.fns P.fns[idx].numSlots.toNat ((ctx.cmap hidx).getD k #[])
      d0 d1 retB ((ctx.liveIn hidx).getD (k + 1) #[]) ((ctx.cmap hidx).getD (k + 1) #[])
      (.call fnIdx argBase retBase) = true)
    (hlback : ∀ v, v < P.fns[idx].numSlots.toNat →
      ((ctx.liveIn hidx).getD (k + 1) #[]).getD v false = true →
      saDescrIsDefSlot P.fns v (.call fnIdx argBase retBase) = false →
      ((ctx.liveIn hidx).getD k #[]).getD v false = true) :
    ∃ s₁ s₁', AVM.dstep P (.call fnIdx argBase retBase) s = .next s₁ ∧
      AVM.dstep ctx.P' (.call fnIdx argB retB) s' = .next s₁' ∧ StateRel_S ctx s₁ s₁' := by
  have hns'_eq : (ctx.fn' hidx).numSlots.toNat = (ctx.b hidx).newNumSlots.toNat :=
    congrArg UInt16.toNat (ctx.fn'_info hidx).2.2.2.2.1
  cases hgetC : P.fns[fnIdx.toNat]? with
  | none => simp [saDescrSlotWf, hgetC] at hdwf
  | some callee =>
    have hcal_lt : fnIdx.toNat < P.fns.size := by
      rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hgetC; cases hgetC
    have hcal_eq : P.fns[fnIdx.toNat]'hcal_lt = callee := by
      rw [Array.getElem?_eq_getElem hcal_lt] at hgetC; exact Option.some.inj hgetC
    have hgetC' : ctx.P'.fns[fnIdx.toNat]? = some (ctx.fn' hcal_lt) :=
      Array.getElem?_eq_getElem (ctx.P'_fns_sz ▸ hcal_lt)
    have har_eq : (ctx.fn' hcal_lt).arity = callee.arity := hcal_eq ▸ (ctx.fn'_info hcal_lt).2.2.1
    have hrc_eq : (ctx.fn' hcal_lt).retCount = callee.retCount :=
      hcal_eq ▸ (ctx.fn'_info hcal_lt).2.2.2.1
    simp only [saDescrSlotWf, saDescrForEachUse, saDescrExtra, hgetC, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse hextra
    have hargs_eq := slotFrameRel_readSlice hfr argBase.toNat argB.toNat callee.arity.toNat hdwf.1
      huse (checkSliceMap_spec hextra)
    have ⟨hsl_c_pos, _, har_le', _, _, hpm0_c, _, _, h0_all_c, _, _⟩ :=
      checkFnSlotAlloc_spec (ctx.alloc_ok hcal_lt)
    have ⟨_, hcsz_c, hclt_c⟩ := ctx.cmap_ok_at hcal_lt (k := 0) hsl_c_pos
    have ⟨_, _, hclt⟩ := ctx.cmap_ok_at hidx hk1
    have hns_c' : (ctx.fn' hcal_lt).numSlots.toNat = (ctx.b hcal_lt).newNumSlots.toNat :=
      congrArg UInt16.toNat (ctx.fn'_info hcal_lt).2.2.2.2.1
    dsimp only [AVM.dstep]; rw [hgetC, hgetC']; dsimp only; rw [har_eq, hrc_eq, ← hargs_eq]
    refine ⟨_, _, rfl, rfl, fnIdx.toNat, hcal_lt, 0, hsl_c_pos,
      by dsimp; rw [hcal_eq], by dsimp; rw [hpm0_c, Nat.add_zero],
      by dsimp; rw [hcal_eq], by dsimp; rw [hcal_eq], hmem, ?_, ?_⟩
    · refine ⟨by rw [initFrame_length', hcal_eq], initFrame_length' _ _,
        ctx.liveRow_sz hcal_lt hsl_c_pos, hcsz_c, fun v hv hl0 => ?_⟩
      have ⟨hv_ar, hcm0⟩ := h0_all_c v hv hl0; refine ⟨hclt_c v hv hl0, ?_⟩
      rw [hcm0, initFrame_getD_lt _ _ (hcal_eq ▸ hv), initFrame_getD_lt _ _ (by omega)]
    · refine StackRel_S.cons hidx hk1 (by dsimp; omega) (by dsimp; rw [hpm1]; omega)
        hs_rc hs'_rc hdwf.2 (by dsimp; rw [hns'_eq]; exact hdwf'.2) hfr.1 hfr.2.1 ?_ (hs_rc ▸ hstk)
      intro v hv hl1
      have hall := (allBelow_iff _ _).mp hchk v hv
      simp only [saDescrDef0?, saDescrDef1?, hl1, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hgetC] at hall
      refine ⟨hclt v hv hl1, ?_⟩; dsimp only
      by_cases hin : retBase.toNat ≤ v ∧ v < retBase.toNat + callee.retCount.toNat
      · have hinB : inRange retBase.toNat callee.retCount.toNat v = true :=
          (inRange_iff _ _ _).mpr hin
        simp only [hin, ↓reduceIte, hinB, beq_iff_eq] at hall ⊢; exact hall
      · have hinF : inRange retBase.toNat callee.retCount.toNat v = false :=
          Bool.eq_false_iff.mpr (fun hb => hin ((inRange_iff _ _ _).mp hb))
        simp only [hin, ↓reduceIte, hinF, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq,
          Bool.not_eq_true'] at hall ⊢
        have hnot_in' : ¬(retB.toNat ≤ (((ctx.cmap hidx).getD k #[]).getD v 0).toNat ∧
            (((ctx.cmap hidx).getD k #[]).getD v 0).toNat < retB.toNat + callee.retCount.toNat) :=
          fun hb => by rw [(inRange_iff _ _ _).mpr hb] at hall; cases hall.2
        rw [hall.1]
        exact ⟨by simpa using hnot_in',
          (hfr.2.2.2.2 v hv (hlback v hv hl1 (by simp [saDescrIsDefSlot, hgetC, hinF]))).2⟩

private theorem step_kept_ret {P : Prog} (ctx : SlotAllocCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} {resBase resB : Slot}
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'.mem)
    (hfr : SlotFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[]) s.frame s'.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'.stk)
    (hdwf : saDescrSlotWf P.fns P.fns[idx] (.ret resBase) = true)
    (huse : saDescrForEachUse P.fns P.fns[idx]
      (fun u => ((ctx.liveIn hidx).getD k #[]).getD u false) (.ret resBase) = true)
    (hextra : checkSliceMap ((ctx.cmap hidx).getD k #[]) resBase.toNat P.fns[idx].retCount.toNat
      resB = true) :
    (∃ res m, AVM.dstep P (.ret resBase) s = .done res m ∧
      AVM.dstep ctx.P' (.ret resB) s' = .done res m) ∨
    (∃ s₁ s₁', AVM.dstep P (.ret resBase) s = .next s₁ ∧
      AVM.dstep ctx.P' (.ret resB) s' = .next s₁' ∧ StateRel_S ctx s₁ s₁') := by
  rcases s with ⟨spc, sfr, src, smem, sstk⟩; rcases s' with ⟨s'pc, s'fr, s'rc, s'mem, s'stk⟩
  dsimp only at hs_rc hs'_rc hmem hfr hstk
  simp only [saDescrSlotWf, saDescrForEachUse, decide_eq_true_eq] at hdwf huse
  have hres_eq := slotFrameRel_readSlice hfr resBase.toNat resB.toNat P.fns[idx].retCount.toNat
    hdwf huse (checkSliceMap_spec hextra)
  dsimp only [AVM.dstep]; rw [hs_rc, hs'_rc, ← hres_eq]
  cases hstk with
  | nil => exact Or.inl ⟨_, _, rfl, by rw [hmem]⟩
  | @cons _ cidx hcidx ck sf sf' rest rest' hck hpc hpc' hrc hrc' hrb_le hrb'_le
      hl1 hl2 hfa hrest =>
    have ⟨_, hcsz_c, _⟩ := ctx.cmap_ok_at hcidx hck
    refine Or.inr ⟨_, _, rfl, rfl, cidx, hcidx, ck, hck, hpc, hpc', hrc, hrc', hmem, ?_,
      hrc ▸ hrest⟩
    let res := AVM.readSlice sfr resBase.toNat P.fns[idx].retCount.toNat
    have hres_len : res.length = P.fns[idx].retCount.toNat := readSlice_length _ _ _
    change SlotFrameRel _ _ _ _ (AVM.writeSlice sf.frame sf.retBase.toNat res)
      (AVM.writeSlice sf'.frame sf'.retBase.toNat res)
    refine ⟨by rw [writeSlice_length']; exact hl1, by rw [writeSlice_length']; exact hl2,
      ctx.liveRow_sz hcidx hck, hcsz_c, fun v hv hlv => ?_⟩
    have ⟨hcv_lt, hcase⟩ := hfa v hv hlv; refine ⟨hcv_lt, ?_⟩
    rw [hs_rc] at hrb_le hrb'_le hcase
    by_cases hin : sf.retBase.toNat ≤ v ∧ v < sf.retBase.toNat + P.fns[idx].retCount.toNat
    · simp only [hin] at hcase
      have hi : v - sf.retBase.toNat < res.length := by omega
      rw [hcase]
      conv => lhs; rw [show v = sf.retBase.toNat + (v - sf.retBase.toNat) by omega]
      rw [writeSlice_getD_in' res sf.frame sf.retBase.toNat _ (by omega) hi,
        writeSlice_getD_in' res sf'.frame sf'.retBase.toNat _ (by omega) hi]
    · simp only [hin, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at hcase
      rw [writeSlice_getD_out' res sf.frame sf.retBase.toNat v (by omega),
        writeSlice_getD_out' res sf'.frame sf'.retBase.toNat _ (by omega)]
      exact hcase.2

private theorem step_kept_sim {P : Prog} (ctx : SlotAllocCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk : k < (ctx.slice hidx).size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'.mem)
    (hfr : SlotFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[]) s.frame s'.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'.stk)
    (hkept : checkKeptInst P.fns P.fns[idx] { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
      (ctx.slice hidx) (ctx.b hidx).pre (ctx.liveIn hidx) (ctx.cmap hidx) (ctx.b hidx).pcMap k =
      true) :
    (∃ res m, AVM.step P s = .done res m ∧ AVM.step ctx.P' s' = .done res m) ∨
    (AVM.step P s = .trap) ∨
    (∃ s₁ s₁', AVM.step P s = .next s₁ ∧ AVM.step ctx.P' s' = .next s₁' ∧
      StateRel_S ctx s₁ s₁') := by
  have ⟨hc, hwf_ins⟩ := ctx.code_get hidx hk; have huse := ctx.liveUse_at hidx hk
  let ins := (ctx.slice hidx)[k]'hk; let j := (ctx.b hidx).pcMap.getD k 0
  let row := (ctx.cmap hidx).getD k #[]; let fn := P.fns[idx]; let fn' := ctx.fn' hidx
  have hgd_sl : (ctx.slice hidx).getD k .trap = ins := by simp [Array.getD, hk, ins]
  unfold checkKeptInst at hkept; simp only [hgd_sl] at hkept
  have hj_lt : j < (ctx.b hidx).pre.size := (ctx.cmap_ok_at hidx hk).1
  rw [Array.getElem?_eq_getElem hj_lt] at hkept; dsimp only at hkept
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hkept
  rcases hkept with ⟨⟨⟨⟨⟨hwf', hins'_eq⟩, hextra⟩, htgt_ok⟩, hfall⟩, hsucc_all⟩
  let ins' := (ctx.b hidx).pre[j]'hj_lt
  let d0 := (instrDef0? ins').getD 0; let d1 := (instrDef1? ins').getD 0
  let argB := (instrCallBases ins').1; let retB := (instrCallBases ins').2
  let resB := instrRetBase ins'
  have hc' : ctx.P'.code[s'.pc]? =
      some (remapInstr (ctx.b hidx).pcMap fn.entry.toNat fn'.entry.toNat ins') := by
    rw [hs'_pc]; exact (ctx.fn'_info hidx).2.2.2.2.2 j hj_lt
  have hstepP : AVM.step P s = AVM.dstep P ins.sem s := by unfold AVM.step; rw [hs_pc, hc]
  have hstepP' : AVM.step ctx.P' s' =
      AVM.dstep ctx.P' (saDescrRemapTgt (ctx.b hidx).pcMap fn.entry.toNat fn'.entry.toNat
        (saDescrRemap (fun u => row.getD u.toNat 0) d0 d1 argB retB resB ins.sem)) s' := by
    unfold AVM.step; rw [hc']; dsimp only [ins']
    rw [sa_sem_remapInstr, hins'_eq, sa_sem_remapSlots]
  have hdwf : saDescrSlotWf P.fns fn ins.sem = true := saDescrSlotWf_of_wf hwf_ins
  have hdwf' : saDescrSlotWf P.fns { fn with numSlots := (ctx.b hidx).newNumSlots }
      (saDescrRemap (fun u => row.getD u.toNat 0) d0 d1 argB retB resB ins.sem) = true := by
    have h := saDescrSlotWf_of_wf hwf'; rwa [hins'_eq, sa_sem_remapSlots] at h
  have hd0_sem : d0 = (saDescrDef0? (saDescrRemap (fun u => row.getD u.toNat 0)
      d0 d1 argB retB resB ins.sem)).getD 0 := by
    have hdi : instrDef0? ins' = saDescrDef0? ins'.sem := by cases ins' <;> rfl
    conv => lhs; dsimp only [d0]; rw [hdi]; dsimp only [ins']; rw [hins'_eq, sa_sem_remapSlots]
  rw [sa_forEachUse_eq_descr] at huse; rw [sa_checkExtra_eq_descr] at hextra
  rw [sa_instrTgt?_eq_descr] at htgt_ok; rw [sa_isTerm_eq_descr] at hfall
  have hsucc_d : ∀ t, t ∈ saDescrSuccs fn.entry.toNat (ctx.slice hidx).size k ins.sem →
      t < (ctx.slice hidx).size ∧
      saDescrCheckSuccMap P.fns fn.numSlots.toNat row d0 d1 retB
        ((ctx.liveIn hidx).getD t #[]) ((ctx.cmap hidx).getD t #[]) ins.sem = true := by
    intro t ht; rw [← sa_instrSuccs_eq_descr] at ht
    have h1 := hsucc_all t ht; simp only [decide_eq_true_eq] at h1
    rwa [sa_checkSuccMap_eq_descr] at h1
  have hlive_d : ∀ t, t ∈ saDescrSuccs fn.entry.toNat (ctx.slice hidx).size k ins.sem →
      ∀ v, v < fn.numSlots.toNat → ((ctx.liveIn hidx).getD t #[]).getD v false = true →
        saDescrIsDefSlot P.fns v ins.sem = false →
        ((ctx.liveIn hidx).getD k #[]).getD v false = true := by
    intro t ht; rw [← sa_instrSuccs_eq_descr] at ht
    have ⟨_, _, h3⟩ := ctx.liveSucc_at hidx hk ht
    exact fun v hv hlt hnd => h3 v hv hlt (by rwa [sa_isDefSlot_eq_descr])
  have hns'_eq : fn'.numSlots.toNat = (ctx.b hidx).newNumSlots.toNat :=
    congrArg UInt16.toNat (ctx.fn'_info hidx).2.2.2.2.1
  have hfall_ok : saDescrIsTerm ins.sem = false →
      k + 1 < (ctx.slice hidx).size ∧ (ctx.b hidx).pcMap.getD (k + 1) 0 = j + 1 := by
    intro hnt
    by_cases hk1 : k + 1 < (ctx.slice hidx).size
    · simp only [hk1, ↓reduceIte, hnt, Bool.false_or, beq_iff_eq] at hfall; exact ⟨hk1, hfall⟩
    · simp only [hk1, ↓reduceIte, hnt] at hfall; cases hfall
  have htgt_u32 : ∀ tgt, saDescrTgt? ins.sem = some tgt →
      fn.entry.toNat ≤ tgt.toNat ∧ tgt.toNat - fn.entry.toNat < (ctx.slice hidx).size ∧
      (UInt32.ofNat (fn'.entry.toNat +
        (ctx.b hidx).pcMap.getD (tgt.toNat - fn.entry.toNat) 0)).toNat =
        fn'.entry.toNat + (ctx.b hidx).pcMap.getD (tgt.toNat - fn.entry.toNat) 0 := by
    intro tgt ht; rw [ht] at htgt_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at htgt_ok
    have hlt32 := ctx.tot_entry_lt32 hidx (ctx.cmap_ok_at hidx htgt_ok.2).1
    exact ⟨htgt_ok.1, htgt_ok.2, by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]⟩
  have hpc1 : s.pc + 1 = fn.entry.toNat + (k + 1) := by dsimp only [fn]; omega
  have hpc1' : (ctx.b hidx).pcMap.getD (k + 1) 0 = j + 1 →
      s'.pc + 1 = fn'.entry.toNat + (ctx.b hidx).pcMap.getD (k + 1) 0 := fun h => by
    dsimp only [fn', j] at h ⊢; omega
  have mkSet1 : ∀ {sd0 : Slot} (val : UInt64),
      saDescrIsTerm ins.sem = false → saDescrDef0? ins.sem = some sd0 →
      saDescrDef1? ins.sem = none →
      sd0.toNat < fn.numSlots.toNat → d0.toNat < (ctx.b hidx).newNumSlots.toNat →
      StateRel_S ctx { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 val }
        { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d0 val } := by
    intro sd0 val hnt h0 h1 hsd hd
    obtain ⟨hk1, hpm1⟩ := hfall_ok hnt
    have hms := saDescrSuccs_fall (e := fn.entry.toNat) hnt hk1; rw [hpc1, hpc1' hpm1]
    exact stateRel_next_set1 ctx hidx val hk1 hs_rc hs'_rc hmem hfr hstk hsd (hns'_eq ▸ hd)
      h0 h1 (hsucc_d _ hms).2 (hlive_d _ hms)
  have mkSet2 : ∀ {sd0 sd1 : Slot} (r0 r1 : UInt64),
      saDescrIsTerm ins.sem = false → saDescrDef0? ins.sem = some sd0 →
      saDescrDef1? ins.sem = some sd1 →
      (if sd0 = sd1 then d0 = d1 else d0 ≠ d1) →
      sd0.toNat < fn.numSlots.toNat → sd1.toNat < fn.numSlots.toNat →
      d0.toNat < (ctx.b hidx).newNumSlots.toNat → d1.toNat < (ctx.b hidx).newNumSlots.toNat →
      StateRel_S ctx
        { s with pc := s.pc + 1, frame := AVM.frameSet (AVM.frameSet s.frame sd0 r0) sd1 r1 }
        { s' with pc := s'.pc + 1, frame := AVM.frameSet (AVM.frameSet s'.frame d0 r0) d1 r1 } := by
    intro sd0 sd1 r0 r1 hnt h0 h1 hdist hsd0 hsd1 hd0 hd1
    obtain ⟨hk1, hpm1⟩ := hfall_ok hnt
    have hms := saDescrSuccs_fall (e := fn.entry.toNat) hnt hk1; rw [hpc1, hpc1' hpm1]
    exact stateRel_next_set2 ctx hidx r0 r1 hk1 hs_rc hs'_rc hmem hfr hstk hsd0 hsd1
      (hns'_eq ▸ hd0) (hns'_eq ▸ hd1) hdist h0 h1 (hsucc_d _ hms).2 (hlive_d _ hms)
  have mkSame : ∀ (m1 : Mem 64),
      saDescrIsTerm ins.sem = false → saDescrDef0? ins.sem = none →
      (∀ f a r, ins.sem ≠ .call f a r) →
      StateRel_S ctx { s with pc := s.pc + 1, mem := m1 }
        { s' with pc := s'.pc + 1, mem := m1 } := by
    intro m1 hnt h0 hnc
    obtain ⟨hk1, hpm1⟩ := hfall_ok hnt
    have hms := saDescrSuccs_fall (e := fn.entry.toNat) hnt hk1; rw [hpc1, hpc1' hpm1]
    exact stateRel_next_same ctx hidx m1 hk1 hs_rc hs'_rc hfr hstk h0 hnc
      (hsucc_d _ hms).2 (hlive_d _ hms)
  have mkCond : ∀ {tgt : UInt32} (cond : Bool),
      saDescrIsTerm ins.sem = false → saDescrTgt? ins.sem = some tgt →
      saDescrDef0? ins.sem = none → (∀ f a r, ins.sem ≠ .call f a r) →
      StateRel_S ctx { s with pc := if cond then tgt.toNat else s.pc + 1 }
        { s' with pc := if cond then (UInt32.ofNat (fn'.entry.toNat +
            (ctx.b hidx).pcMap.getD (tgt.toNat - fn.entry.toNat) 0)).toNat else s'.pc + 1 } := by
    intro tgt cond hnt ht h0 hnc
    obtain ⟨hk1, hpm1⟩ := hfall_ok hnt; obtain ⟨hle_e, hoff_lt, htgt_nat⟩ := htgt_u32 tgt ht
    cases cond
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hpc1, hpc1' hpm1, ← hmem]
      have hms := saDescrSuccs_fall (e := fn.entry.toNat) hnt hk1
      exact stateRel_next_same ctx hidx s.mem hk1 hs_rc hs'_rc hfr hstk h0 hnc
        (hsucc_d _ hms).2 (hlive_d _ hms)
    · simp only [↓reduceIte]
      have hms := saDescrSuccs_tgt (e := fn.entry.toNat) (n := (ctx.slice hidx).size) (k := k) ht
      rw [state_with_pc s (fn.entry.toNat + (tgt.toNat - fn.entry.toNat))
          (by dsimp only [fn] at hle_e ⊢; omega) rfl,
        state_with_pc s' (fn'.entry.toNat + (ctx.b hidx).pcMap.getD (tgt.toNat - fn.entry.toNat) 0)
          htgt_nat hmem.symm]
      exact stateRel_next_same ctx hidx s.mem hoff_lt hs_rc hs'_rc hfr hstk h0 hnc
        (hsucc_d _ hms).2 (hlive_d _ hms)
  rw [hstepP, hstepP']
  revert huse hextra hdwf hdwf' hd0_sem hsucc_d hlive_d hfall_ok htgt_u32
    mkSet1 mkSet2 mkSame mkCond
  generalize ins.sem = d
  intro huse hextra hdwf hdwf' hd0_sem hsucc_d hlive_d hfall_ok htgt_u32
    mkSet1 mkSet2 mkSame mkCond
  cases d with
  | const dst v =>
    simp only [saDescrRemap, saDescrSlotWf, decide_eq_true_eq] at hdwf hdwf'
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1 v rfl rfl rfl hdwf hdwf'⟩)
  | un f dst a =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]; rw [← slotFrameRel_get hfr hdwf.2 huse]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1 _ rfl rfl rfl hdwf.1 hdwf'.1⟩)
  | bin f dst a b =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← slotFrameRel_get hfr hdwf.1.2 huse.1, ← slotFrameRel_get hfr hdwf.2 huse.2]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1 _ rfl rfl rfl hdwf.1.1 hdwf'.1.1⟩)
  | binI f dst a imm =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]; rw [← slotFrameRel_get hfr hdwf.2 huse]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1 _ rfl rfl rfl hdwf.1 hdwf'.1⟩)
  | binTrap f dst a b =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← slotFrameRel_get hfr hdwf.1.2 huse.1, ← slotFrameRel_get hfr hdwf.2 huse.2]
    cases f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) with
    | none => exact Or.inr (Or.inl rfl)
    | some v => exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1 v rfl rfl rfl hdwf.1.1 hdwf'.1.1⟩)
  | tern f dst a b c =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← slotFrameRel_get hfr hdwf.1.1.2 huse.1.1, ← slotFrameRel_get hfr hdwf.1.2 huse.1.2,
      ← slotFrameRel_get hfr hdwf.2 huse.2]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1 _ rfl rfl rfl hdwf.1.1.1 hdwf'.1.1.1⟩)
  | bin2 f sd0 sd1 a b =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse
    have hdist : if sd0 = sd1 then d0 = d1 else d0 ≠ d1 := by
      simp only [saDescrExtra] at hextra
      by_cases he : sd0 = sd1 <;> simp [he] at hextra ⊢ <;> exact hextra
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← slotFrameRel_get hfr hdwf.1.2 huse.1, ← slotFrameRel_get hfr hdwf.2 huse.2]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet2 _ _ rfl rfl rfl hdist
      hdwf.1.1.1 hdwf.1.1.2 hdwf'.1.1.1 hdwf'.1.1.2⟩)
  | tern2 f sd0 sd1 a b c =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse
    have hdist : if sd0 = sd1 then d0 = d1 else d0 ≠ d1 := by
      simp only [saDescrExtra] at hextra
      by_cases he : sd0 = sd1 <;> simp [he] at hextra ⊢ <;> exact hextra
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← slotFrameRel_get hfr hdwf.1.1.2 huse.1.1, ← slotFrameRel_get hfr hdwf.1.2 huse.1.2,
      ← slotFrameRel_get hfr hdwf.2 huse.2]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet2 _ _ rfl rfl rfl hdist
      hdwf.1.1.1.1 hdwf.1.1.1.2 hdwf'.1.1.1.1 hdwf'.1.1.1.2⟩)
  | ld bytes isBool dst a mask =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← slotFrameRel_get hfr hdwf.2 huse, congrArg AVM.memLoad hmem.symm]
    cases AVM.memLoad s.mem bytes isBool (AVM.frameGet s.frame a) mask with
    | none => exact Or.inr (Or.inl rfl)
    | some v => exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1 v rfl rfl rfl hdwf.1 hdwf'.1⟩)
  | st bytes v a =>
    simp only [saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true, decide_eq_true_eq] at hdwf huse
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← slotFrameRel_get hfr hdwf.1 huse.1, ← slotFrameRel_get hfr hdwf.2 huse.2, ← hmem]
    cases AVM.memStore s.mem bytes (AVM.frameGet s.frame a) (AVM.frameGet s.frame v) with
    | none => exact Or.inr (Or.inl rfl)
    | some m1 =>
      exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSame m1 rfl rfl (fun _ _ _ h => by cases h)⟩)
  | br cond tgt =>
    cases cond with
    | none =>
      obtain ⟨hle_e, hoff_lt, htgt_nat⟩ := htgt_u32 tgt rfl
      have hms := saDescrSuccs_tgt (e := fn.entry.toNat) (n := (ctx.slice hidx).size) (k := k)
        (d := .br none tgt) rfl
      refine Or.inr (Or.inr ⟨_, _, rfl, rfl, ?_⟩)
      rw [state_with_pc s (fn.entry.toNat + (tgt.toNat - fn.entry.toNat))
          (by dsimp only [fn] at hle_e ⊢; omega) rfl,
        state_with_pc s' (fn'.entry.toNat + (ctx.b hidx).pcMap.getD (tgt.toNat - fn.entry.toNat) 0)
          htgt_nat hmem.symm]
      exact stateRel_next_same ctx hidx s.mem hoff_lt hs_rc hs'_rc hfr hstk rfl
        (fun _ _ _ h => by cases h) (hsucc_d _ hms).2 (hlive_d _ hms)
    | some c =>
      simp only [saDescrSlotWf, saDescrForEachUse, decide_eq_true_eq] at hdwf huse
      dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]; rw [← slotFrameRel_get hfr hdwf huse]
      exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkCond _ rfl rfl rfl (fun _ _ _ h => by cases h)⟩)
  | call fnIdx argBase retBase =>
    obtain ⟨hk1, hpm1⟩ := hfall_ok rfl; simp only [saDescrRemap] at hdwf'
    have hms := saDescrSuccs_fall (e := fn.entry.toNat) (d := .call fnIdx argBase retBase) rfl hk1
    exact Or.inr (Or.inr (step_kept_call ctx hidx hk1 hpm1 hs_pc hs'_pc hs_rc hs'_rc hmem hfr hstk
      hdwf hdwf' huse hextra (hsucc_d _ hms).2 (hlive_d _ hms)))
  | ret resBase =>
    rcases step_kept_ret ctx hidx hs_rc hs'_rc hmem hfr hstk hdwf huse hextra with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
  | trap => exact Or.inr (Or.inl rfl)
  | ldx bytes scale dst b i disp mask =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← slotFrameRel_get hfr hdwf.1.2 huse.1, ← slotFrameRel_get hfr hdwf.2 huse.2,
      congrArg AVM.memLoad hmem.symm]
    cases AVM.memLoad s.mem bytes false
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< scale) + disp) mask with
    | none => exact Or.inr (Or.inl rfl)
    | some v => exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1 v rfl rfl rfl hdwf.1.1 hdwf'.1.1⟩)
  | stx bytes scale v b i disp =>
    simp only [saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true, decide_eq_true_eq] at hdwf huse
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← slotFrameRel_get hfr hdwf.1.1 huse.1.1, ← slotFrameRel_get hfr hdwf.1.2 huse.1.2,
      ← slotFrameRel_get hfr hdwf.2 huse.2, ← hmem]
    cases AVM.memStore s.mem bytes
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< scale) + disp)
        (AVM.frameGet s.frame v) with
    | none => exact Or.inr (Or.inl rfl)
    | some m1 =>
      exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSame m1 rfl rfl (fun _ _ _ h => by cases h)⟩)
  | ldd bytes dst b disp mask =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← slotFrameRel_get hfr hdwf.2 huse, congrArg AVM.memLoad hmem.symm]
    cases AVM.memLoad s.mem bytes false (AVM.frameGet s.frame b + disp) mask with
    | none => exact Or.inr (Or.inl rfl)
    | some v => exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1 v rfl rfl rfl hdwf.1 hdwf'.1⟩)
  | std bytes v b disp =>
    simp only [saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true, decide_eq_true_eq] at hdwf huse
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← slotFrameRel_get hfr hdwf.1 huse.1, ← slotFrameRel_get hfr hdwf.2 huse.2, ← hmem]
    cases AVM.memStore s.mem bytes (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
    | none => exact Or.inr (Or.inl rfl)
    | some m1 =>
      exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSame m1 rfl rfl (fun _ _ _ h => by cases h)⟩)
  | brc p a b tgt =>
    simp only [saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true, decide_eq_true_eq] at hdwf huse
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← slotFrameRel_get hfr hdwf.1 huse.1, ← slotFrameRel_get hfr hdwf.2 huse.2]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkCond _ rfl rfl rfl (fun _ _ _ h => by cases h)⟩)
  | brcI p a imm tgt =>
    simp only [saDescrSlotWf, saDescrForEachUse, decide_eq_true_eq] at hdwf huse
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]; rw [← slotFrameRel_get hfr hdwf huse]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkCond _ rfl rfl rfl (fun _ _ _ h => by cases h)⟩)
  | brv p b i tgt =>
    simp only [saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true, decide_eq_true_eq] at hdwf huse
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← slotFrameRel_get hfr hdwf.1 huse.1, ← slotFrameRel_get hfr hdwf.2 huse.2,
      congrArg AVM.memLoad hmem.symm]
    cases AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + AVM.frameGet s.frame i) 0xff with
    | none => exact Or.inr (Or.inl rfl)
    | some v =>
      exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkCond (p v) rfl rfl rfl (fun _ _ _ h => by cases h)⟩)
  | incbr i lim tgt =>
    obtain ⟨hk1, hpm1⟩ := hfall_ok rfl; obtain ⟨hle_e, hoff_lt, htgt_nat⟩ := htgt_u32 tgt rfl
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, saDescrExtra, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hdwf hdwf' huse hextra
    have hi_eq := slotFrameRel_get hfr hdwf.1 huse.1
    have hlim_eq := slotFrameRel_get hfr hdwf.2 huse.2
    have hd0_eq : d0 = row.getD i.toNat 0 := by simpa [saDescrRemap, saDescrDef0?] using hd0_sem
    have hvlim_eq :
        AVM.frameGet (AVM.frameSet s.frame i (AVM.frameGet s.frame i + 1)) lim =
        AVM.frameGet (AVM.frameSet s'.frame (row.getD i.toNat 0)
          (AVM.frameGet s'.frame (row.getD i.toNat 0) + 1)) (row.getD lim.toNat 0) := by
      rw [← hi_eq]
      rcases hextra with rfl | hne
      · simp only [AVM.frameGet]
        rw [frameSet_getD_eq (by rw [hfr.1]; exact hdwf.1),
          frameSet_getD_eq (by rw [hfr.2.1, hns'_eq]; exact hdwf'.1)]
      · by_cases heq : lim = i
        · subst heq; exact absurd rfl hne
        · simp only [AVM.frameGet]
          rw [frameSet_getD_ne s.frame i _ (fun h => heq (UInt16.toNat.inj h)),
            frameSet_getD_ne s'.frame (row.getD i.toNat 0) _
              (fun h => hne (UInt16.toNat.inj h).symm)]
          exact hlim_eq
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]; rw [← hvlim_eq, ← hi_eq]
    by_cases hcond : AVM.frameGet s.frame i + 1 <
        AVM.frameGet (AVM.frameSet s.frame i (AVM.frameGet s.frame i + 1)) lim
    · simp only [hcond, ↓reduceIte]
      have hms := saDescrSuccs_tgt (e := fn.entry.toNat) (n := (ctx.slice hidx).size) (k := k)
        (d := .incbr i lim tgt) rfl
      have htgt_add : tgt.toNat = fn.entry.toNat + (tgt.toNat - fn.entry.toNat) := by
        dsimp only [fn] at hle_e ⊢; omega
      refine Or.inr (Or.inr ⟨_, _, rfl, rfl, ?_⟩)
      rw [state_with_pc_frame s (fn.entry.toNat + (tgt.toNat - fn.entry.toNat)) htgt_add rfl,
        state_with_pc_frame s'
          (fn'.entry.toNat + (ctx.b hidx).pcMap.getD (tgt.toNat - fn.entry.toNat) 0)
          htgt_nat (by rw [← hd0_eq])]
      exact stateRel_next_set1 ctx hidx _ hoff_lt hs_rc hs'_rc hmem hfr hstk hdwf.1
        (by rw [hd0_eq, hns'_eq]; exact hdwf'.1) rfl rfl (hsucc_d _ hms).2 (hlive_d _ hms)
    · simp only [hcond, ↓reduceIte]
      have hms := saDescrSuccs_fall (e := fn.entry.toNat) (d := .incbr i lim tgt) rfl hk1
      refine Or.inr (Or.inr ⟨_, _, rfl, rfl, ?_⟩); rw [hpc1, hpc1' hpm1, ← hd0_eq]
      exact stateRel_next_set1 ctx hidx _ hk1 hs_rc hs'_rc hmem hfr hstk hdwf.1
        (by rw [hd0_eq, hns'_eq]; exact hdwf'.1) rfl rfl (hsucc_d _ hms).2 (hlive_d _ hms)

/-- Per-step simulation soundness of `checkFnSlotAlloc`: every `AVM.step` in `P` either halts
equally, traps in `P`, stutters `0` steps in `P'` (eliminated `.mov`/`.zext`), or steps in
lockstep with `P'`, preserving `StateRel_S`. -/
public theorem checkFnSlotAlloc_sound {P : Prog} (ctx : SlotAllocCtx P) {s s' : AVM.State}
    (hrel : StateRel_S ctx s s') :
    (∃ res m, AVM.step P s = .done res m ∧ AVM.step ctx.P' s' = .done res m) ∨
    (AVM.step P s = .trap) ∨
    (∃ s₁, AVM.step P s = .next s₁ ∧ StateRel_S ctx s₁ s') ∨
    (∃ s₁ s₁', AVM.step P s = .next s₁ ∧ AVM.step ctx.P' s' = .next s₁' ∧
      StateRel_S ctx s₁ s₁') := by
  obtain ⟨idx, hidx, k, hk, hs_pc, hs'_pc, hs_rc, hs'_rc, hmem, hfr, hstk⟩ := hrel
  have ⟨_, _, _, _, _, _, _, _, _, _, hchk_all⟩ := checkFnSlotAlloc_spec (ctx.alloc_ok hidx)
  have hchk := hchk_all k hk
  have hgd : (ctx.slice hidx).getD k .trap = (ctx.slice hidx)[k]'hk := by simp [Array.getD, hk]
  unfold checkSlotInst at hchk; simp only [hgd] at hchk
  cases hcp : isCopyInstr ((ctx.slice hidx)[k]'hk) with
  | none =>
    rw [hcp] at hchk
    rcases step_kept_sim ctx hidx hk hs_pc hs'_pc hs_rc hs'_rc hmem hfr hstk hchk with
      h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr h3))
  | some pair =>
    rcases pair with ⟨d, a⟩; rw [hcp] at hchk; dsimp only at hchk
    by_cases helim : (k + 1 < (ctx.slice hidx).size &&
        (ctx.b hidx).pcMap.getD (k + 1) 0 == (ctx.b hidx).pcMap.getD k 0) = true
    · simp only [helim, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at helim
      obtain ⟨hk1, hpm_eq⟩ := helim
      have ⟨hc, hwf_ins⟩ := ctx.code_get hidx hk; have huse := ctx.liveUse_at hidx hk
      obtain ⟨hsem, hdef, hfu, hsucc, hwf_cp⟩ :=
        sa_isCopyInstr_spec (fns := P.fns) (fn := P.fns[idx]) hcp
      rw [hwf_cp, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hwf_ins
      rw [hfu] at huse
      have hmem_s : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k
          ((ctx.slice hidx)[k]'hk) := by rw [hsucc]; simp [hk1]
      have ⟨_, hlsz, hlback⟩ := ctx.liveSucc_at hidx hk hmem_s
      have ⟨_, hcsz, hclt⟩ := ctx.cmap_ok_at hidx hk1
      have ha_eq := slotFrameRel_get hfr hwf_ins.2 huse
      have hstep : AVM.step P s =
          .next { s with pc := P.fns[idx].entry.toNat + (k + 1),
                         frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a) } := by
        unfold AVM.step; rw [hs_pc, hc]; dsimp only; rw [hsem]; dsimp only [AVM.dstep, id]
        congr 1; congr 1; omega
      refine Or.inr (Or.inr (Or.inl ⟨_, hstep, idx, hidx, k + 1, hk1, rfl,
        by rw [hs'_pc, hpm_eq], hs_rc, hs'_rc, hmem, ?_, hstk⟩))
      refine ⟨by simpa [AVM.frameSet] using hfr.1, hfr.2.1, hlsz, hcsz, fun v hv hl1 => ?_⟩
      refine ⟨hclt v hv hl1, ?_⟩
      have hall := (allBelow_iff _ _).mp hchk v hv
      simp only [hl1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hall
      by_cases hvd : v = d.toNat
      · simp only [hvd, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hall
        rw [hvd, hall, frameSet_getD_eq (by rw [hfr.1]; exact hwf_ins.1)]; exact ha_eq
      · have hbf : (v == d.toNat) = false := beq_false_of_ne hvd
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hall
        rw [hall, frameSet_getD_ne s.frame d _ hvd]
        exact (hfr.2.2.2.2 v hv (hlback v hv hl1 (by rw [hdef]; exact hbf))).2
    · have helimF : (k + 1 < (ctx.slice hidx).size &&
          (ctx.b hidx).pcMap.getD (k + 1) 0 == (ctx.b hidx).pcMap.getD k 0) = false :=
        Bool.eq_false_iff.mpr helim
      simp only [helimF, Bool.false_eq_true, ↓reduceIte] at hchk
      rcases step_kept_sim ctx hidx hk hs_pc hs'_pc hs_rc hs'_rc hmem hfr hstk hchk with
        h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inr h3))

/-! ## 3. Initialization, `slotAlloc_avm_sim`, `slotAlloc_fn_spec`, and `Verified6` -/

private theorem findIdx?_loop_lt' {α : Type} (p : α → Bool) (xs : Array α) :
    ∀ i k, Array.findIdx?.loop p xs i = some k → k < xs.size := by
  intro i k h; unfold Array.findIdx?.loop at h
  split at h
  · next hi =>
    split at h
    · cases h; exact hi
    · exact findIdx?_loop_lt' p xs (i + 1) k h
  · cases h

private theorem stateRel_of_init_slot {P : Prog} (ctx : SlotAllocCtx P) (fnName : String)
    (args : List UInt64) (m : Mem 64) {idx : Nat} (hfind : P.findFn fnName = some idx) :
    StateRel_S ctx (AVM.init P fnName args m) (AVM.init ctx.P' fnName args m) := by
  have hlt : idx < P.fns.size := by
    have hpwf := ctx.hwf; simp only [Prog.wf, Bool.and_eq_true, beq_iff_eq] at hpwf
    have hlt_n := findIdx?_loop_lt' (· == fnName) P.fnNames 0 idx hfind; omega
  have ⟨hsl_pos, _, har_le', _, _, hpm0, _, _, h0_all, _, _⟩ :=
    checkFnSlotAlloc_spec (ctx.alloc_ok hlt)
  have ⟨_, hcsz, hclt⟩ := ctx.cmap_ok_at hlt (k := 0) hsl_pos
  have hget : P.fns[idx]? = some P.fns[idx] := Array.getElem?_eq_getElem hlt
  have hfind' : ctx.P'.findFn fnName = some idx := by
    unfold Prog.findFn; rw [ctx.P'_fnNames]; exact hfind
  have hget' : ctx.P'.fns[idx]? = some (ctx.fn' hlt) :=
    Array.getElem?_eq_getElem (ctx.P'_fns_sz ▸ hlt)
  have hns'_eq : (ctx.fn' hlt).numSlots.toNat = (ctx.b hlt).newNumSlots.toNat :=
    congrArg UInt16.toNat (ctx.fn'_info hlt).2.2.2.2.1
  refine ⟨idx, hlt, 0, hsl_pos, by simp [AVM.init, hfind, hget],
    by simp [AVM.init, hfind', hget', hpm0], by simp [AVM.init, hfind, hget],
    by simp [AVM.init, hfind', hget', (ctx.fn'_info hlt).2.2.2.1],
    by simp [AVM.init, hfind, hget, hfind', hget'], ?_, ?_⟩
  · simp only [AVM.init, hfind, hget, hfind', hget']
    refine ⟨initFrame_length' _ _, initFrame_length' _ _,
      ctx.liveRow_sz hlt hsl_pos, hcsz, fun v hv hl0 => ?_⟩
    have ⟨hv_ar, hcm0⟩ := h0_all v hv hl0; refine ⟨hclt v hv hl0, ?_⟩
    rw [hcm0, initFrame_getD_lt _ _ hv, initFrame_getD_lt _ _ (by omega)]
  · simp only [AVM.init, hfind, hget, hfind', hget']; exact StackRel_S.nil

private theorem run_of_init_none_false' {P : Prog} (fn : String) (args : List UInt64)
    (m m' : Mem 64) (n : Nat) (rs : List UInt64) (hnone : P.findFn fn = none)
    (hrun : AVM.run P n (AVM.init P fn args m) = .done rs m') : False := by
  cases n with
  | zero => simp [AVM.run] at hrun
  | succ _ =>
    have hstep : AVM.step P (AVM.init P fn args m) = .trap := by simp [AVM.step, AVM.init, hnone]
    simp [AVM.run, hstep] at hrun

private theorem slotAlloc_sound_aux {P : Prog} (ctx : SlotAllocCtx P) {vs : List UInt64}
    {m' : Mem 64} :
    ∀ (steps : Nat) (s s' : AVM.State), StateRel_S ctx s s' →
      AVM.run P steps s = .done vs m' →
      ∃ steps', AVM.run ctx.P' steps' s' = .done vs m'
  | 0, _, _, _, hrun => by simp [AVM.run] at hrun
  | steps + 1, s, s', hrel, hrun => by
    rcases checkFnSlotAlloc_sound ctx hrel with
      ⟨res, m, hd1, hd2⟩ | htrap | ⟨s₁, hs1, hrel1⟩ | ⟨s₁, s₁', hs1, hs1', hrel1⟩
    · simp only [AVM.run, hd1] at hrun; cases hrun; exact ⟨1, by simp [AVM.run, hd2]⟩
    · simp [AVM.run, htrap] at hrun
    · simp only [AVM.run, hs1] at hrun; exact slotAlloc_sound_aux ctx steps s₁ s' hrel1 hrun
    · simp only [AVM.run, hs1] at hrun
      obtain ⟨steps', h'⟩ := slotAlloc_sound_aux ctx steps s₁ s₁' hrel1 hrun
      exact ⟨steps' + 1, by simp [AVM.run, hs1', h']⟩

/-- End-to-end `AVM.run` simulation soundness for `slotAlloc P`. -/
public theorem slotAlloc_avm_sim {P : Prog} {fn : String} {args : List UInt64} {m m' : Mem 64}
    {steps : Nat} {vs : List UInt64} (hwf : Prog.wf P = true)
    (hrun : AVM.run P steps (AVM.init P fn args m) = .done vs m') :
    ∃ steps', AVM.run (slotAlloc P) steps' (AVM.init (slotAlloc P) fn args m) = .done vs m' := by
  unfold slotAlloc
  by_cases hguard : (!P.wf || !progClosed P || P.fns.size == 0) = true
  · simp only [hguard, ↓reduceIte]; exact ⟨steps, hrun⟩
  · have hgf : (!P.wf || !progClosed P || P.fns.size == 0) = false := Bool.eq_false_iff.mpr hguard
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    have ⟨_, hcl, hpos⟩ := slotAlloc_guard_false hgf
    cases hb : buildAllSlotFns P 0 #[] 0 false with
    | none => exact ⟨steps, hrun⟩
    | some pair =>
      rcases pair with ⟨builds, tot⟩; dsimp only
      let ctx : SlotAllocCtx P := ⟨builds, tot, hwf, hcl, hpos, hb⟩
      cases hfind : P.findFn fn with
      | none => exact False.elim (run_of_init_none_false' fn args m m' steps vs hfind hrun)
      | some _ =>
        exact slotAlloc_sound_aux ctx steps _ _ (stateRel_of_init_slot ctx fn args m hfind) hrun

/-- `slotAlloc P` preserves function indices and signatures (`arity`, `retCount`). -/
public theorem slotAlloc_fn_spec (P : Prog) (name : String) {idx : Nat} {fn : FnInfo}
    (hfind : P.findFn name = some idx) (hfn : P.fns[idx]? = some fn) :
    let fn' := (slotAlloc P).fns[idx]?.getD default
    (slotAlloc P).findFn name = some idx ∧ (slotAlloc P).fns[idx]? = some fn' ∧
    fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount := by
  have hlt : idx < P.fns.size := by
    rcases Nat.lt_or_ge idx P.fns.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hfn; cases hfn
  have hfn_eq : P.fns[idx]'hlt = fn := by
    rw [Array.getElem?_eq_getElem hlt] at hfn; exact Option.some.inj hfn
  unfold slotAlloc
  by_cases hguard : (!P.wf || !progClosed P || P.fns.size == 0) = true
  · simp only [hguard, ↓reduceIte, hfn, Option.getD_some, hfind, and_self]
  · have hgf : (!P.wf || !progClosed P || P.fns.size == 0) = false := Bool.eq_false_iff.mpr hguard
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    have ⟨hwf, hcl, hpos⟩ := slotAlloc_guard_false hgf
    cases hb : buildAllSlotFns P 0 #[] 0 false with
    | none => simp only [hfn, Option.getD_some, hfind, and_self]
    | some pair =>
      rcases pair with ⟨builds, tot⟩; dsimp only
      let ctx : SlotAllocCtx P := ⟨builds, tot, hwf, hcl, hpos, hb⟩
      have hfind' : ctx.P'.findFn name = some idx := by
        unfold Prog.findFn; rw [ctx.P'_fnNames]; exact hfind
      have hget' : ctx.P'.fns[idx]? = some (ctx.fn' hlt) :=
        Array.getElem?_eq_getElem (ctx.P'_fns_sz ▸ hlt)
      change let fn' := ctx.P'.fns[idx]?.getD default
        ctx.P'.findFn name = some idx ∧ ctx.P'.fns[idx]? = some fn' ∧
        fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount
      dsimp only; rw [hget', Option.getD_some]
      exact ⟨hfind', rfl, hfn_eq ▸ (ctx.fn'_info hlt).2.2.1, hfn_eq ▸ (ctx.fn'_info hlt).2.2.2.1⟩

/-- `FastInterp.slotAlloc` preserves the entry function index. -/
public theorem slotAlloc_findFn {P : Prog} {name : String} {idx : Nat} {info : FnInfo}
    (hFind : P.findFn name = some idx) (hEntry : P.fns[idx]? = some info) :
    (FastInterp.slotAlloc P).findFn name = some idx :=
  (slotAlloc_fn_spec P name hFind hEntry).1

/-- `FastInterp.slotAlloc` preserves existence of the entry `FnInfo` at `idx`. -/
public theorem slotAlloc_entryInfo {P : Prog} {name : String} {idx : Nat} {info : FnInfo}
    (hFind : P.findFn name = some idx) (hEntry : P.fns[idx]? = some info) :
    (FastInterp.slotAlloc P).fns[idx]? = some ((FastInterp.slotAlloc P).fns[idx]?.getD default) :=
  (slotAlloc_fn_spec P name hFind hEntry).2.1

/-- `FastInterp.slotAlloc` preserves existence of the entry `FnInfo` for any `P' = slotAlloc P`. -/
public theorem slotAllocWith_entryInfo {P P' : Prog} {name : String} {idx : Nat} {info : FnInfo}
    (hFind : P.findFn name = some idx) (hEntry : P.fns[idx]? = some info)
    (hP : P' = FastInterp.slotAlloc P) :
    P'.fns[idx]? = some (P'.fns[idx]?.getD default) := by
  subst hP; exact slotAlloc_entryInfo hFind hEntry

/-- Post-compile bytecode slot allocation preserves `VerifiedProg` (`<= std3`). -/
public theorem VerifiedProg.slotAlloc {M : Module} {P : Prog} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hr : VerifiedProg M P fn Pre Post) :
    VerifiedProg M (FastInterp.slotAlloc P) fn Pre Post where
  wf := slotAlloc_wf P hr.wf
  closed := slotAlloc_closed P hr.closed
  fnSpec := by
    intro g hg; obtain ⟨idx, info, hfind, hget, har⟩ := hr.fnSpec hg
    have hs := slotAlloc_fn_spec P g.name hfind hget
    exact ⟨idx, _, hs.1, hs.2.1, by rw [hs.2.2.1]; exact har⟩
  compileSound := by
    intro g fuel args m res m' hg hrun
    obtain ⟨steps, hrunA⟩ := hr.compileSound hg hrun
    exact slotAlloc_avm_sim hr.wf hrunA
  avmSpec := by
    intro bs1 bs2 n hPre hfit64
    obtain ⟨steps, rc, m', hrunA, hpost⟩ := hr.avmSpec bs1 bs2 n hPre hfit64
    obtain ⟨steps', hrunA'⟩ := slotAlloc_avm_sim hr.wf hrunA
    exact ⟨steps', rc, m', hrunA', hpost⟩

/-- Apply a precomputed `P' = FastInterp.slotAlloc V.P` to `V : Verified6` without recomputing
`slotAlloc`, preserving `M`, `fn`, `entryIdx`, `Pre`, `Post`, termination, and soundness
(`<= std3`). -/
@[expose] public def Verified6.slotAllocWith (V : Verified6) (P' : Prog)
    (hP : P' = FastInterp.slotAlloc V.P) : Verified6 :=
  let entryInfo' := P'.fns[V.entryIdx]?.getD default
  let hComp' := hP.symm ▸ VerifiedProg.slotAlloc V.hComp
  let hFind' := hP.symm ▸ slotAlloc_findFn V.hFind V.hEntry
  let hEntry' := slotAllocWith_entryInfo V.hFind V.hEntry hP
  { M := V.M, P := P', fn := V.fn, entryIdx := V.entryIdx, entryInfo := entryInfo',
    Pre := V.Pre, Post := V.Post, hComp := hComp', hfn := V.hfn, hSig := V.hSig,
    hFind := hFind', hEntry := hEntry',
    hHalts := verifiedProg_halts hComp' V.hfn V.hSig hFind' hEntry',
    hSound := verifiedProg_sound hComp' V.hfn V.hSig hFind' hEntry' }

/-- Apply verified bytecode slot allocation (`FastInterp.slotAlloc`) to any `Verified6` bundle
(composes directly before `Verified6.fuse`: `V.slotAlloc.fuse`). -/
@[expose] public def Verified6.slotAlloc (V : Verified6) : Verified6 :=
  V.slotAllocWith (FastInterp.slotAlloc V.P) rfl

end LeanQbe.T.FastInterp
