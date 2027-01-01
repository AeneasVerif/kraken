/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.BroadcastBase

/-!
# Broadcast `vecOk` Preservation, Progress & `Kahn4RunValid` (`MlDsa4Bio.BroadcastStep`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Per-Core Expected-IO Milestone Lookups & `vecOk` Preservation -/

private theorem step_imp {a b c d : Nat} (h : a < b → c < d) (heq : b = a → c < d) :
    a < b + 1 → c < d := fun hlt => if h1 : a < b then h h1 else heq (by omega)

private theorem expectedIo_waits (fam : MlDsa4BioBroadcastFam) :
    let L := bcastLayout fam
    ((∀ k, (k = L.c0W2a ∨ k = L.c0W2b) → L.expectedIo 0 k = .evWait 0x04#32) ∧
     (∀ k, (k = L.c0W6a ∨ k = L.c0W6b) → L.expectedIo 0 k = .evWait 0x40#32)) ∧
    ((∀ k, (k = L.c1W3a ∨ k = L.c1W3b) → L.expectedIo 1 k = .evWait 0x08#32) ∧
     (∀ k, (k = L.c1W7a ∨ k = L.c1W7b) → L.expectedIo 1 k = .evWait 0x80#32) ∧
     L.expectedIo 1 L.c1Pop1 = .fifoPop 1 canonicalHaltCmd) ∧
    ((∀ k, (k = L.c2W0a ∨ k = L.c2W0b) → L.expectedIo 2 k = .evWait 0x01#32) ∧
     (∀ k, (k = L.c2W3a ∨ k = L.c2W3b) → L.expectedIo 2 k = .evWait 0x08#32) ∧
     (∀ k, (k = L.c2W4a ∨ k = L.c2W4b) → L.expectedIo 2 k = .evWait 0x10#32) ∧
     (∀ k, (k = L.c2W7a ∨ k = L.c2W7b) → L.expectedIo 2 k = .evWait 0x80#32) ∧
     L.expectedIo 2 L.c2Pop2 = .fifoPop 2 canonicalHaltCmd) ∧
    ((∀ k, (k = L.c3W1a ∨ k = L.c3W1b) → L.expectedIo 3 k = .evWait 0x02#32) ∧
     (∀ k, (k = L.c3W3a ∨ k = L.c3W3b) → L.expectedIo 3 k = .evWait 0x08#32) ∧
     (∀ k, (k = L.c3W5a ∨ k = L.c3W5b) → L.expectedIo 3 k = .evWait 0x20#32) ∧
     (∀ k, (k = L.c3W7a ∨ k = L.c3W7b) → L.expectedIo 3 k = .evWait 0x80#32) ∧
     L.expectedIo 3 L.c3Pop3 = .fifoPop 3 canonicalHaltCmd) := by
  cases fam <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    (try
      intro k h
      rcases h with rfl | rfl) <;> decide

private theorem vecOk_step0 (L : BcastLayout) (hord : L.orderOk) (p0 p1 p2 p3 : Nat)
    (hok : L.vecOk ⟨p0, p1, p2, p3⟩) (hlt : p0 < L.len0)
    (hw2 : p0 = L.c0W2a ∨ p0 = L.c0W2b →
      (L.c3Set2a < p3 ∧ p0 ≤ L.c0Clr87a) ∨ (L.c3Set2b < p3 ∧ p0 ≤ L.c0Clr87b))
    (hw6 : p0 = L.c0W6a ∨ p0 = L.c0W6b →
      (L.c3Set6a < p3 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c3Set6b < p3 ∧ p0 ≤ L.c0Clr78b)) :
    L.vecOk ⟨p0 + 1, p1, p2, p3⟩ := by
  unfold BcastLayout.orderOk at hord
  unfold BcastLayout.vecOk at hok ⊢
  simp only [Vec4.get, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : CoreId).val = 3 from rfl] at hok ⊢
  rcases hok with ⟨_, hb1, hb2, hb3, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    f14, f15, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩
  refine ⟨by omega, hb1, hb2, hb3, f1, f2, step_imp f3 (fun h => by
      have := hw2 (.inl h)
      omega),
    fun h => Nat.lt_succ_of_lt (f4 h), fun h => Nat.lt_succ_of_lt (f5 h),
    fun h => Nat.lt_succ_of_lt (f6 h), f7, f8,
      step_imp f9 (fun h => by
          have := hw6 (.inl h)
          omega),
    fun h => Nat.lt_succ_of_lt (f10 h), fun h => Nat.lt_succ_of_lt (f11 h),
    fun h => Nat.lt_succ_of_lt (f12 h), fun h => Nat.lt_succ_of_lt (f13 h), f14, f15, g1, g2,
    step_imp g3 (fun h => by
        have := hw2 (.inr h)
        omega),
    fun h => Nat.lt_succ_of_lt (g4 h), fun h => Nat.lt_succ_of_lt (g5 h),
    fun h => Nat.lt_succ_of_lt (g6 h), g7, g8,
      step_imp g9 (fun h => by
          have := hw6 (.inr h)
          omega),
    fun h => Nat.lt_succ_of_lt (g10 h), fun h => Nat.lt_succ_of_lt (g11 h),
    fun h => Nat.lt_succ_of_lt (g12 h)⟩

private theorem vecOk_step1 (L : BcastLayout) (hord : L.orderOk) (p0 p1 p2 p3 : Nat)
    (hok : L.vecOk ⟨p0, p1, p2, p3⟩) (hlt : p1 < L.len1)
    (hw3 : p1 = L.c1W3a ∨ p1 = L.c1W3b →
      (L.c0Set3a < p0 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c0Set3b < p0 ∧ p0 ≤ L.c0Clr78b))
    (hw7 : p1 = L.c1W7a ∨ p1 = L.c1W7b →
      (L.c0Set7a < p0 ∧ p0 ≤ L.c0Clr87b) ∨ (L.c0Set7b < p0))
    (hpop1 : p1 = L.c1Pop1 → L.c0Push1 < p0) :
    L.vecOk ⟨p0, p1 + 1, p2, p3⟩ := by
  unfold BcastLayout.orderOk at hord
  unfold BcastLayout.vecOk at hok ⊢
  simp only [Vec4.get, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : CoreId).val = 3 from rfl] at hok ⊢
  rcases hok with ⟨hb0, _, hb2, hb3, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    f14, f15, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩
  refine ⟨hb0, by omega, hb2, hb3, fun h => Nat.lt_succ_of_lt (f1 h), f2, f3,
    step_imp f4 (fun h => by
        have := hw3 (.inl h)
        omega), f5, f6,
    fun h => Nat.lt_succ_of_lt (f7 h), f8, f9,
      step_imp f10 (fun h => by
          have := hw7 (.inl h)
          omega),
    f11, f12, step_imp f13 hpop1, fun h => Nat.lt_succ_of_lt (f14 h), f15,
    fun h => Nat.lt_succ_of_lt (g1 h), g2, g3,
    step_imp g4 (fun h => by
        have := hw3 (.inr h)
        have := f13 (by omega)
        omega), g5, g6,
    fun h => Nat.lt_succ_of_lt (g7 h), g8, g9,
    step_imp g10 (fun h => by
        have := hw7 (.inr h)
        have := g4 (by omega)
        omega), g11, g12⟩

private theorem vecOk_step2 (L : BcastLayout) (hord : L.orderOk) (p0 p1 p2 p3 : Nat)
    (hok : L.vecOk ⟨p0, p1, p2, p3⟩) (hlt : p2 < L.len2)
    (hw0 : p2 = L.c2W0a ∨ p2 = L.c2W0b →
      (L.c1Set0a < p1 ∧ p0 ≤ L.c0Clr87a) ∨ (L.c1Set0b < p1 ∧ p0 ≤ L.c0Clr87b))
    (hw3 : p2 = L.c2W3a ∨ p2 = L.c2W3b →
      (L.c0Set3a < p0 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c0Set3b < p0 ∧ p0 ≤ L.c0Clr78b))
    (hw4 : p2 = L.c2W4a ∨ p2 = L.c2W4b →
      (L.c1Set4a < p1 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c1Set4b < p1 ∧ p0 ≤ L.c0Clr78b))
    (hw7 : p2 = L.c2W7a ∨ p2 = L.c2W7b →
      (L.c0Set7a < p0 ∧ p0 ≤ L.c0Clr87b) ∨ (L.c0Set7b < p0))
    (hpop2 : p2 = L.c2Pop2 → L.c1Push2 < p1) :
    L.vecOk ⟨p0, p1, p2 + 1, p3⟩ := by
  unfold BcastLayout.orderOk at hord
  unfold BcastLayout.vecOk at hok ⊢
  simp only [Vec4.get, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : CoreId).val = 3 from rfl] at hok ⊢
  rcases hok with ⟨hb0, hb1, _, hb3, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    f14, f15, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩
  refine ⟨hb0, hb1, by omega, hb3, step_imp f1 (fun h => by
      have := hw0 (.inl h)
      omega),
    fun h => Nat.lt_succ_of_lt (f2 h), f3, f4,
      step_imp f5 (fun h => by
          have := hw3 (.inl h)
          omega),
    f6, step_imp f7 (fun h => by
        have := hw4 (.inl h)
        omega), fun h => Nat.lt_succ_of_lt (f8 h),
    f9, f10, step_imp f11 (fun h => by
        have := hw7 (.inl h)
        omega), f12, f13,
    step_imp f14 hpop2, fun h => Nat.lt_succ_of_lt (f15 h),
    step_imp g1 (fun h => by
      have := hw0 (.inr h)
      have := f14 (by omega)
      have := f13 (by omega)
      omega),
    fun h => Nat.lt_succ_of_lt (g2 h), g3, g4,
    step_imp g5 (fun h => by
      have := hw3 (.inr h)
      have := f14 (by omega)
      have := f13 (by omega)
      omega),
    g6, step_imp g7 (fun h => by
        have := hw4 (.inr h)
        have := g5 (by omega)
        omega),
    fun h => Nat.lt_succ_of_lt (g8 h), g9, g10,
    step_imp g11 (fun h => by
        have := hw7 (.inr h)
        have := g5 (by omega)
        omega), g12⟩

private theorem vecOk_step3 (L : BcastLayout) (hord : L.orderOk) (p0 p1 p2 p3 : Nat)
    (hok : L.vecOk ⟨p0, p1, p2, p3⟩) (hlt : p3 < L.len3)
    (hw1 : p3 = L.c3W1a ∨ p3 = L.c3W1b →
      (L.c2Set1a < p2 ∧ p0 ≤ L.c0Clr87a) ∨ (L.c2Set1b < p2 ∧ p0 ≤ L.c0Clr87b))
    (hw3 : p3 = L.c3W3a ∨ p3 = L.c3W3b →
      (L.c0Set3a < p0 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c0Set3b < p0 ∧ p0 ≤ L.c0Clr78b))
    (hw5 : p3 = L.c3W5a ∨ p3 = L.c3W5b →
      (L.c2Set5a < p2 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c2Set5b < p2 ∧ p0 ≤ L.c0Clr78b))
    (hw7 : p3 = L.c3W7a ∨ p3 = L.c3W7b →
      (L.c0Set7a < p0 ∧ p0 ≤ L.c0Clr87b) ∨ (L.c0Set7b < p0))
    (hpop3 : p3 = L.c3Pop3 → L.c2Push3 < p2) :
    L.vecOk ⟨p0, p1, p2, p3 + 1⟩ := by
  unfold BcastLayout.orderOk at hord
  unfold BcastLayout.vecOk at hok ⊢
  simp only [Vec4.get, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : CoreId).val = 3 from rfl] at hok ⊢
  rcases hok with ⟨hb0, hb1, hb2, _, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    f14, f15, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩
  refine ⟨hb0, hb1, hb2, by omega, f1, step_imp f2 (fun h => by
      have := hw1 (.inl h)
      omega),
    fun h => Nat.lt_succ_of_lt (f3 h), f4, f5,
      step_imp f6 (fun h => by
          have := hw3 (.inl h)
          omega),
    f7, step_imp f8 (fun h => by
        have := hw5 (.inl h)
        omega), fun h => Nat.lt_succ_of_lt (f9 h),
    f10, f11, step_imp f12 (fun h => by
        have := hw7 (.inl h)
        omega), f13, f14, step_imp f15 hpop3,
    g1, step_imp g2 (fun h => by
      have := hw1 (.inr h)
      have := f15 (by omega)
      have := f14 (by omega)
      have := f13 (by omega)
      omega),
    fun h => Nat.lt_succ_of_lt (g3 h), g4, g5,
    step_imp g6 (fun h => by
      have := hw3 (.inr h)
      have := f15 (by omega)
      have := f14 (by omega)
      have := f13 (by omega)
      omega),
    g7, step_imp g8 (fun h => by
        have := hw5 (.inr h)
        have := g6 (by omega)
        omega),
    fun h => Nat.lt_succ_of_lt (g9 h), g10, g11,
    step_imp g12 (fun h => by
        have := hw7 (.inr h)
        have := g6 (by omega)
        omega)⟩

private theorem bcast_wait_true {P : Prop} [Decidable P] {m : BitVec 32} {v : BitVec 24}
    (hm : m ≠ 0#32) (hiff : (m &&& (0#8 ++ v)) ≠ 0#32 ↔ decide P = true)
    (h : m = 0#32 ∨ (m &&& (0#8 ++ v)) ≠ 0#32) : P :=
  of_decide_eq_true (hiff.mp (h.resolve_left hm))

private theorem bcast_pop_lt {a b c : Nat} {x : BitVec 32}
    (h : ∃ rest, List.drop (if a < a then 1 else 0) (if b < c then [x] else []) = x :: rest) :
    b < c :=
  Classical.byContradiction fun hle => by simp [hle, Nat.lt_irrefl] at h

private theorem bcast_push_ok (a b c d : Nat) (x : BitVec 32) :
    (List.drop (if a < b then 1 else 0) (if c < d then [x] else [])).length < bioFifoDepth := by
  by_cases h1 : a < b <;> by_cases h2 : c < d <;> simp [h1, h2, bioFifoDepth]

private theorem bcast_pop_nonempty {a b c d : Nat} {x : BitVec 32} (h1 : ¬ a < b) (h2 : c < d) :
    ∃ rest, List.drop (if a < b then 1 else 0) (if c < d then [x] else []) = x :: rest := by
  simp only [h1, h2, ↓reduceIte]
  exact ⟨[], rfl⟩

theorem bcast_vecOk_step (fam : MlDsa4BioBroadcastFam) (p : Vec4 Nat) (c : CoreId)
    (hok : (bcastLayout fam).vecOk p) (hcan : (bcastRun fam).coreCanAdvance c p) :
    (bcastLayout fam).vecOk (p.set c (p.get c + 1)) := by
  let L := bcastLayout fam
  have hord := bcast_orderOk fam
  have hw := expectedIo_waits fam
  have hadv := hcan.2
  rw [bcast_ioAt_eq fam c (p.get c) hcan.1] at hadv
  have hlt := hcan.1
  rcases p with ⟨p0, p1, p2, p3⟩
  have hfc := bcast_fifo_closed fam ⟨p0, p1, p2, p3⟩ ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1⟩
  have hP := packEv8_wait_iff
    (decide ((L.c1Set0a < p1 ∧ p0 ≤ L.c0Clr87a) ∨ (L.c1Set0b < p1 ∧ p0 ≤ L.c0Clr87b)))
    (decide ((L.c2Set1a < p2 ∧ p0 ≤ L.c0Clr87a) ∨ (L.c2Set1b < p2 ∧ p0 ≤ L.c0Clr87b)))
    (decide ((L.c3Set2a < p3 ∧ p0 ≤ L.c0Clr87a) ∨ (L.c3Set2b < p3 ∧ p0 ≤ L.c0Clr87b)))
    (decide ((L.c0Set3a < p0 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c0Set3b < p0 ∧ p0 ≤ L.c0Clr78b)))
    (decide ((L.c1Set4a < p1 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c1Set4b < p1 ∧ p0 ≤ L.c0Clr78b)))
    (decide ((L.c2Set5a < p2 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c2Set5b < p2 ∧ p0 ≤ L.c0Clr78b)))
    (decide ((L.c3Set6a < p3 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c3Set6b < p3 ∧ p0 ≤ L.c0Clr78b)))
    (decide ((L.c0Set7a < p0 ∧ p0 ≤ L.c0Clr87b) ∨ (L.c0Set7b < p0)))
  rcases coreId_cases4 c with rfl | rfl | rfl | rfl
  · refine vecOk_step0 L hord p0 p1 p2 p3 hok hlt
      (fun hp => bcast_wait_true (by decide) hP.2.2.1 (by
        simpa [Vec4.get, hw.1.1 p0 hp, bcastRun, evBits_mk, L] using hadv))
      (fun hp => bcast_wait_true (by decide) hP.2.2.2.2.2.2.1 (by
        simpa [Vec4.get, hw.1.2 p0 hp, bcastRun, evBits_mk, L] using hadv))
  · refine vecOk_step1 L hord p0 p1 p2 p3 hok hlt
      (fun hp => bcast_wait_true (by decide) hP.2.2.2.1 (by
        simpa [Vec4.get, hw.2.1.1 p1 hp, bcastRun, evBits_mk, L] using hadv))
      (fun hp => bcast_wait_true (by decide) hP.2.2.2.2.2.2.2 (by
        simpa [Vec4.get, hw.2.1.2.1 p1 hp, bcastRun, evBits_mk, L] using hadv))
      (fun hp => by
        subst hp
        rw [show (Vec4.mk p0 L.c1Pop1 p2 p3).get 1 = L.c1Pop1 from rfl, hw.2.1.2.2] at hadv
        dsimp only [Kahn4Run.expectedFifo] at hadv
        rw [hfc.2.1, hfc.2.2.2.2.2.1] at hadv
        exact bcast_pop_lt hadv)
  · refine vecOk_step2 L hord p0 p1 p2 p3 hok hlt
      (fun hp => bcast_wait_true (by decide) hP.1 (by
        simpa [Vec4.get, hw.2.2.1.1 p2 hp, bcastRun, evBits_mk, L] using hadv))
      (fun hp => bcast_wait_true (by decide) hP.2.2.2.1 (by
        simpa [Vec4.get, hw.2.2.1.2.1 p2 hp, bcastRun, evBits_mk, L] using hadv))
      (fun hp => bcast_wait_true (by decide) hP.2.2.2.2.1 (by
        simpa [Vec4.get, hw.2.2.1.2.2.1 p2 hp, bcastRun, evBits_mk, L] using hadv))
      (fun hp => bcast_wait_true (by decide) hP.2.2.2.2.2.2.2 (by
        simpa [Vec4.get, hw.2.2.1.2.2.2.1 p2 hp, bcastRun, evBits_mk, L] using hadv))
      (fun hp => by
        subst hp
        rw [show (Vec4.mk p0 p1 L.c2Pop2 p3).get 2 = L.c2Pop2 from rfl, hw.2.2.1.2.2.2.2] at hadv
        dsimp only [Kahn4Run.expectedFifo] at hadv
        rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1] at hadv
        exact bcast_pop_lt hadv)
  · refine vecOk_step3 L hord p0 p1 p2 p3 hok hlt
      (fun hp => bcast_wait_true (by decide) hP.2.1 (by
        simpa [Vec4.get, hw.2.2.2.1 p3 hp, bcastRun, evBits_mk, L] using hadv))
      (fun hp => bcast_wait_true (by decide) hP.2.2.2.1 (by
        simpa [Vec4.get, hw.2.2.2.2.1 p3 hp, bcastRun, evBits_mk, L] using hadv))
      (fun hp => bcast_wait_true (by decide) hP.2.2.2.2.2.1 (by
        simpa [Vec4.get, hw.2.2.2.2.2.1 p3 hp, bcastRun, evBits_mk, L] using hadv))
      (fun hp => bcast_wait_true (by decide) hP.2.2.2.2.2.2.2 (by
        simpa [Vec4.get, hw.2.2.2.2.2.2.1 p3 hp, bcastRun, evBits_mk, L] using hadv))
      (fun hp => by
        subst hp
        rw [show (Vec4.mk p0 p1 p2 L.c3Pop3).get 3 = L.c3Pop3 from rfl, hw.2.2.2.2.2.2.2] at hadv
        dsimp only [Kahn4Run.expectedFifo] at hadv
        rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2] at hadv
        exact bcast_pop_lt hadv)

/-! ## 2. O(1) Deadlock-Free Progress & `Kahn4RunValid` Certificate -/

private theorem bcast_deadlock_absurd (L : BcastLayout) (hord : L.orderOk)
    (p0 p1 p2 p3 : Nat) (hok : L.vecOk ⟨p0, p1, p2, p3⟩)
    (hpos : 0 < (L.len0 - p0) + (L.len1 - p1) + (L.len2 - p2) + (L.len3 - p3))
    (h0 : p0 = L.len0 ∨ (p0 = L.c0W2a ∧ p3 ≤ L.c3Set2a) ∨ (p0 = L.c0W6a ∧ p3 ≤ L.c3Set6a) ∨
      (p0 = L.c0W2b ∧ p3 ≤ L.c3Set2b) ∨ (p0 = L.c0W6b ∧ p3 ≤ L.c3Set6b))
    (h1 : p1 = L.len1 ∨ (p1 = L.c1W3a ∧ p0 ≤ L.c0Set3a) ∨ (p1 = L.c1W7a ∧ p0 ≤ L.c0Set7a) ∨
      (p1 = L.c1Pop1 ∧ p0 ≤ L.c0Push1) ∨ (p1 = L.c1W3b ∧ p0 ≤ L.c0Set3b) ∨
      (p1 = L.c1W7b ∧ p0 ≤ L.c0Set7b))
    (h2 : p2 = L.len2 ∨ (p2 = L.c2W0a ∧ p1 ≤ L.c1Set0a) ∨ (p2 = L.c2W3a ∧ p0 ≤ L.c0Set3a) ∨
      (p2 = L.c2W4a ∧ p1 ≤ L.c1Set4a) ∨ (p2 = L.c2W7a ∧ p0 ≤ L.c0Set7a) ∨
      (p2 = L.c2Pop2 ∧ p1 ≤ L.c1Push2) ∨ (p2 = L.c2W0b ∧ p1 ≤ L.c1Set0b) ∨
      (p2 = L.c2W3b ∧ p0 ≤ L.c0Set3b) ∨ (p2 = L.c2W4b ∧ p1 ≤ L.c1Set4b) ∨
      (p2 = L.c2W7b ∧ p0 ≤ L.c0Set7b))
    (h3 : p3 = L.len3 ∨ (p3 = L.c3W1a ∧ p2 ≤ L.c2Set1a) ∨ (p3 = L.c3W3a ∧ p0 ≤ L.c0Set3a) ∨
      (p3 = L.c3W5a ∧ p2 ≤ L.c2Set5a) ∨ (p3 = L.c3W7a ∧ p0 ≤ L.c0Set7a) ∨
      (p3 = L.c3Pop3 ∧ p2 ≤ L.c2Push3) ∨ (p3 = L.c3W1b ∧ p2 ≤ L.c2Set1b) ∨
      (p3 = L.c3W3b ∧ p0 ≤ L.c0Set3b) ∨ (p3 = L.c3W5b ∧ p2 ≤ L.c2Set5b) ∨
      (p3 = L.c3W7b ∧ p0 ≤ L.c0Set7b)) : False := by
  unfold BcastLayout.orderOk at hord
  unfold BcastLayout.vecOk at hok
  simp only [Vec4.get, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : CoreId).val = 3 from rfl] at hok
  rcases hok with ⟨_, _, _, _, _, _, _, h1w3a, h2w3a, h3w3a, _, _, _, h1w7a, h2w7a, h3w7a,
    _, _, _, _, _, _, h1w3b, h2w3b, h3w3b, _, _, _, h1w7b, h2w7b, h3w7b⟩
  rcases h0 with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · have : p1 = L.len1 := by
      rcases h1 with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have : p2 = L.len2 := by
      rcases h2 with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
        ⟨_, h⟩ <;> omega
    have : p3 = L.len3 := by
      rcases h3 with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
        ⟨_, h⟩ <;> omega
    omega
  · have : p1 ≤ L.c1W3a := Classical.byContradiction fun _ => by
      have := h1w3a (by omega)
      omega
    have : p1 = L.c1W3a := by rcases h1 with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      omega
    have : p2 ≤ L.c2W3a := Classical.byContradiction fun _ => by
      have := h2w3a (by omega)
      omega
    have : p2 = L.c2W3a := by rcases h2 with h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rcases h3 with h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ <;> omega
  · have : p1 ≤ L.c1W7a := Classical.byContradiction fun _ => by
      have := h1w7a (by omega)
      omega
    have : p1 = L.c1W7a := by rcases h1 with h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      omega
    have : p2 ≤ L.c2W7a := Classical.byContradiction fun _ => by
      have := h2w7a (by omega)
      omega
    have : p2 = L.c2W7a := by rcases h2 with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rcases h3 with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ <;> omega
  · have : p1 ≤ L.c1W3b := Classical.byContradiction fun _ => by
      have := h1w3b (by omega)
      omega
    have : p1 = L.c1W3b := by rcases h1 with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      omega
    have : p2 ≤ L.c2W3b := Classical.byContradiction fun _ => by
      have := h2w3b (by omega)
      omega
    have : p2 = L.c2W3b := by rcases h2 with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rcases h3 with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ <;> omega
  · have : p1 ≤ L.c1W7b := Classical.byContradiction fun _ => by
      have := h1w7b (by omega)
      omega
    have : p1 = L.c1W7b := by rcases h1 with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;>
      omega
    have : p2 ≤ L.c2W7b := Classical.byContradiction fun _ => by
      have := h2w7b (by omega)
      omega
    have : p2 = L.c2W7b := by rcases h2 with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    rcases h3 with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨h, _⟩ <;> omega

private theorem wait_blk_le {P Q : Prop} [Decidable (P ∨ Q)] {m : BitVec 32} {v : BitVec 24}
    (hiff : (m &&& (0#8 ++ v)) ≠ 0#32 ↔ decide (P ∨ Q) = true)
    (ha : ¬ (m = 0#32 ∨ (m &&& (0#8 ++ v)) ≠ 0#32)) : ¬ P ∧ ¬ Q :=
  ⟨fun h => ha (.inr (hiff.mpr (decide_eq_true (.inl h)))),
   fun h => ha (.inr (hiff.mpr (decide_eq_true (.inr h))))⟩

theorem bcast_progress (fam : MlDsa4BioBroadcastFam) (p : Vec4 Nat)
    (hok : (bcastLayout fam).vecOk p) (hpos : 0 < (bcastRun fam).vecRem p) :
    ∃ c, (bcastRun fam).coreCanAdvance c p := by
  let L := bcastLayout fam
  have hord : L.orderOk := bcast_orderOk fam
  refine Classical.byContradiction fun hno => ?_
  have hn : ∀ c : CoreId, p.get c < (bcastRun fam).lens c →
      ¬ match L.expectedIo c (p.get c) with
        | .fifoPop fid v => ∃ rest, (bcastRun fam).expectedFifo fid p = v :: rest
        | .fifoPush fid _ => ((bcastRun fam).expectedFifo fid p).length < bioFifoDepth
        | .evWait m32 => m32 = 0#32 ∨ (m32 &&& (0#8 ++ L.evBits p)) ≠ 0#32
        | _ => True := fun c hlt hadv => hno ⟨c, hlt, by rwa [bcast_ioAt_eq fam c (p.get c) hlt]⟩
  rcases p with ⟨p0, p1, p2, p3⟩
  have hfc := bcast_fifo_closed fam ⟨p0, p1, p2, p3⟩ ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1⟩
  have ho : L.orderOk := hord
  unfold BcastLayout.orderOk at ho
  have hokE : L.vecOk ⟨p0, p1, p2, p3⟩ := hok
  unfold BcastLayout.vecOk at hokE
  simp only [Vec4.get, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : CoreId).val = 3 from rfl] at hokE
  rcases hokE with ⟨hb0, hb1, hb2, hb3, _, h3w1a, h0w2a, _, _, _, h2w4a, h3w5a, h0w6a,
    _, _, _, _, _, _, h2w0b, h3w1b, h0w2b, _, _, _, h2w4b, h3w5b, h0w6b, _⟩
  have hP := packEv8_wait_iff
    (decide ((L.c1Set0a < p1 ∧ p0 ≤ L.c0Clr87a) ∨ (L.c1Set0b < p1 ∧ p0 ≤ L.c0Clr87b)))
    (decide ((L.c2Set1a < p2 ∧ p0 ≤ L.c0Clr87a) ∨ (L.c2Set1b < p2 ∧ p0 ≤ L.c0Clr87b)))
    (decide ((L.c3Set2a < p3 ∧ p0 ≤ L.c0Clr87a) ∨ (L.c3Set2b < p3 ∧ p0 ≤ L.c0Clr87b)))
    (decide ((L.c0Set3a < p0 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c0Set3b < p0 ∧ p0 ≤ L.c0Clr78b)))
    (decide ((L.c1Set4a < p1 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c1Set4b < p1 ∧ p0 ≤ L.c0Clr78b)))
    (decide ((L.c2Set5a < p2 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c2Set5b < p2 ∧ p0 ≤ L.c0Clr78b)))
    (decide ((L.c3Set6a < p3 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c3Set6b < p3 ∧ p0 ≤ L.c0Clr78b)))
    (decide ((L.c0Set7a < p0 ∧ p0 ≤ L.c0Clr87b) ∨ (L.c0Set7b < p0)))
  have h0 : p0 = L.len0 ∨ (p0 = L.c0W2a ∧ p3 ≤ L.c3Set2a) ∨ (p0 = L.c0W6a ∧ p3 ≤ L.c3Set6a) ∨
      (p0 = L.c0W2b ∧ p3 ≤ L.c3Set2b) ∨ (p0 = L.c0W6b ∧ p3 ≤ L.c3Set6b) := by
    by_cases hlt : p0 < L.len0
    · have ha := hn 0 hlt
      rcases expectedIo0_cases L p0 with ⟨h, he⟩ | ⟨h, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
        ⟨h, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩
      all_goals
        rw [show (Vec4.mk p0 p1 p2 p3).get 0 = p0 from rfl, he] at ha
        try exact absurd trivial ha
      · exact (ha (by
          dsimp only [Kahn4Run.expectedFifo]
          rw [hfc.1, hfc.2.2.2.2.1]
          change ∃ rest, List.drop (if L.c0Pop0 < p0 then 1 else 0) [canonicalHaltCmd] =
            canonicalHaltCmd :: rest
          rw [ite_eq_right (fun _ => by omega)]
          exact ⟨[], rfl⟩)).elim
      · have hfl := wait_blk_le hP.2.2.1 (by rwa [evBits_mk] at ha)
        rcases h with rfl | rfl
        · simp [show p3 ≤ L.c3Set2a by omega]
        · simp [show p3 ≤ L.c3Set2b by omega]
      · have hfl := wait_blk_le hP.2.2.2.2.2.2.1 (by rwa [evBits_mk] at ha)
        rcases h with rfl | rfl
        · simp [show p3 ≤ L.c3Set6a by omega]
        · simp [show p3 ≤ L.c3Set6b by omega]
      · exact (ha (by
          dsimp only [Kahn4Run.expectedFifo]
          rw [hfc.2.1, hfc.2.2.2.2.2.1]
          exact bcast_push_ok ..)).elim
    · exact .inl (by omega)
  have h1 : p1 = L.len1 ∨ (p1 = L.c1W3a ∧ p0 ≤ L.c0Set3a) ∨ (p1 = L.c1W7a ∧ p0 ≤ L.c0Set7a) ∨
      (p1 = L.c1Pop1 ∧ p0 ≤ L.c0Push1) ∨ (p1 = L.c1W3b ∧ p0 ≤ L.c0Set3b) ∨
      (p1 = L.c1W7b ∧ p0 ≤ L.c0Set7b) := by
    by_cases hlt : p1 < L.len1
    · have ha := hn 1 hlt
      rcases expectedIo1_cases L p1 with ⟨_, he⟩ | ⟨h, he⟩ | ⟨_, he⟩ | ⟨h, he⟩ |
        ⟨h, he⟩ | ⟨_, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, he | he⟩
      all_goals
        rw [show (Vec4.mk p0 p1 p2 p3).get 1 = p1 from rfl, he] at ha
        try exact absurd trivial ha
      · have hfl := wait_blk_le hP.2.2.2.1 (by rwa [evBits_mk] at ha)
        rcases h with rfl | rfl
        · have hle : p0 ≤ L.c0Set3a := Classical.byContradiction fun _ =>
            hfl.1 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w6a (by omega)
              have := h3w5a (by omega)
              have := h2w4a (by omega)
              omega⟩
          simp [hle]
        · have hle : p0 ≤ L.c0Set3b := Classical.byContradiction fun _ =>
            hfl.2 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w6b (by omega)
              have := h3w5b (by omega)
              have := h2w4b (by omega)
              omega⟩
          simp [hle]
      · have hfl := wait_blk_le hP.2.2.2.2.2.2.2 (by rwa [evBits_mk] at ha)
        rcases h with rfl | rfl
        · have hle : p0 ≤ L.c0Set7a := Classical.byContradiction fun _ =>
            hfl.1 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w2b (by omega)
              have := h3w1b (by omega)
              have := h2w0b (by omega)
              omega⟩
          simp [hle]
        · simp [show p0 ≤ L.c0Set7b by omega]
      · have hle : p0 ≤ L.c0Push1 := Classical.byContradiction fun _ => ha (by
          dsimp only [Kahn4Run.expectedFifo]
          rw [hfc.2.1, hfc.2.2.2.2.2.1]
          change ∃ rest,
            List.drop (if L.c1Pop1 < p1 then 1 else 0)
              (if L.c0Push1 < p0 then [canonicalHaltCmd] else []) = canonicalHaltCmd :: rest
          exact bcast_pop_nonempty (by omega) (by omega))
        simp [h, hle]
      · exact (ha (by
          dsimp only [Kahn4Run.expectedFifo]
          rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
          exact bcast_push_ok ..)).elim
    · exact .inl (by omega)
  have h2 : p2 = L.len2 ∨ (p2 = L.c2W0a ∧ p1 ≤ L.c1Set0a) ∨ (p2 = L.c2W3a ∧ p0 ≤ L.c0Set3a) ∨
      (p2 = L.c2W4a ∧ p1 ≤ L.c1Set4a) ∨ (p2 = L.c2W7a ∧ p0 ≤ L.c0Set7a) ∨
      (p2 = L.c2Pop2 ∧ p1 ≤ L.c1Push2) ∨ (p2 = L.c2W0b ∧ p1 ≤ L.c1Set0b) ∨
      (p2 = L.c2W3b ∧ p0 ≤ L.c0Set3b) ∨ (p2 = L.c2W4b ∧ p1 ≤ L.c1Set4b) ∨
      (p2 = L.c2W7b ∧ p0 ≤ L.c0Set7b) := by
    by_cases hlt : p2 < L.len2
    · have ha := hn 2 hlt
      rcases expectedIo2_cases L p2 with ⟨h, he⟩ | ⟨_, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
        ⟨_, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨_, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩
      all_goals
        rw [show (Vec4.mk p0 p1 p2 p3).get 2 = p2 from rfl, he] at ha
        try exact absurd trivial ha
      · have hfl := wait_blk_le hP.1 (by rwa [evBits_mk] at ha)
        rcases h with rfl | rfl
        · have hle : p1 ≤ L.c1Set0a := Classical.byContradiction fun _ =>
            hfl.1 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w2a (by omega)
              have := h3w1a (by omega)
              omega⟩
          simp [hle]
        · have hle : p1 ≤ L.c1Set0b := Classical.byContradiction fun _ =>
            hfl.2 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w2b (by omega)
              have := h3w1b (by omega)
              omega⟩
          simp [hle]
      · have hfl := wait_blk_le hP.2.2.2.1 (by rwa [evBits_mk] at ha)
        rcases h with rfl | rfl
        · have hle : p0 ≤ L.c0Set3a := Classical.byContradiction fun _ =>
            hfl.1 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w6a (by omega)
              have := h3w5a (by omega)
              omega⟩
          simp [hle]
        · have hle : p0 ≤ L.c0Set3b := Classical.byContradiction fun _ =>
            hfl.2 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w6b (by omega)
              have := h3w5b (by omega)
              omega⟩
          simp [hle]
      · have hfl := wait_blk_le hP.2.2.2.2.1 (by rwa [evBits_mk] at ha)
        rcases h with rfl | rfl
        · have hle : p1 ≤ L.c1Set4a := Classical.byContradiction fun _ =>
            hfl.1 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w6a (by omega)
              have := h3w5a (by omega)
              omega⟩
          simp [hle]
        · have hle : p1 ≤ L.c1Set4b := Classical.byContradiction fun _ =>
            hfl.2 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w6b (by omega)
              have := h3w5b (by omega)
              omega⟩
          simp [hle]
      · have hfl := wait_blk_le hP.2.2.2.2.2.2.2 (by rwa [evBits_mk] at ha)
        rcases h with rfl | rfl
        · have hle : p0 ≤ L.c0Set7a := Classical.byContradiction fun _ =>
            hfl.1 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w2b (by omega)
              have := h3w1b (by omega)
              omega⟩
          simp [hle]
        · simp [show p0 ≤ L.c0Set7b by omega]
      · have hle : p1 ≤ L.c1Push2 := Classical.byContradiction fun _ => ha (by
          dsimp only [Kahn4Run.expectedFifo]
          rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
          change ∃ rest,
            List.drop (if L.c2Pop2 < p2 then 1 else 0)
              (if L.c1Push2 < p1 then [canonicalHaltCmd] else []) = canonicalHaltCmd :: rest
          exact bcast_pop_nonempty (by omega) (by omega))
        simp [h, hle]
      · exact (ha (by
          dsimp only [Kahn4Run.expectedFifo]
          rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
          exact bcast_push_ok ..)).elim
    · exact .inl (by omega)
  have h3 : p3 = L.len3 ∨ (p3 = L.c3W1a ∧ p2 ≤ L.c2Set1a) ∨ (p3 = L.c3W3a ∧ p0 ≤ L.c0Set3a) ∨
      (p3 = L.c3W5a ∧ p2 ≤ L.c2Set5a) ∨ (p3 = L.c3W7a ∧ p0 ≤ L.c0Set7a) ∨
      (p3 = L.c3Pop3 ∧ p2 ≤ L.c2Push3) ∨ (p3 = L.c3W1b ∧ p2 ≤ L.c2Set1b) ∨
      (p3 = L.c3W3b ∧ p0 ≤ L.c0Set3b) ∨ (p3 = L.c3W5b ∧ p2 ≤ L.c2Set5b) ∨
      (p3 = L.c3W7b ∧ p0 ≤ L.c0Set7b) := by
    by_cases hlt : p3 < L.len3
    · have ha := hn 3 hlt
      rcases expectedIo3_cases L p3 with ⟨h, he⟩ | ⟨_, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
        ⟨_, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩
      all_goals
        rw [show (Vec4.mk p0 p1 p2 p3).get 3 = p3 from rfl, he] at ha
        try exact absurd trivial ha
      · have hfl := wait_blk_le hP.2.1 (by rwa [evBits_mk] at ha)
        rcases h with rfl | rfl
        · have hle : p2 ≤ L.c2Set1a := Classical.byContradiction fun _ =>
            hfl.1 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w2a (by omega)
              omega⟩
          simp [hle]
        · have hle : p2 ≤ L.c2Set1b := Classical.byContradiction fun _ =>
            hfl.2 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w2b (by omega)
              omega⟩
          simp [hle]
      · have hfl := wait_blk_le hP.2.2.2.1 (by rwa [evBits_mk] at ha)
        rcases h with rfl | rfl
        · have hle : p0 ≤ L.c0Set3a := Classical.byContradiction fun _ =>
            hfl.1 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w6a (by omega)
              omega⟩
          simp [hle]
        · have hle : p0 ≤ L.c0Set3b := Classical.byContradiction fun _ =>
            hfl.2 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w6b (by omega)
              omega⟩
          simp [hle]
      · have hfl := wait_blk_le hP.2.2.2.2.2.1 (by rwa [evBits_mk] at ha)
        rcases h with rfl | rfl
        · have hle : p2 ≤ L.c2Set5a := Classical.byContradiction fun _ =>
            hfl.1 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w6a (by omega)
              omega⟩
          simp [hle]
        · have hle : p2 ≤ L.c2Set5b := Classical.byContradiction fun _ =>
            hfl.2 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w6b (by omega)
              omega⟩
          simp [hle]
      · have hfl := wait_blk_le hP.2.2.2.2.2.2.2 (by rwa [evBits_mk] at ha)
        rcases h with rfl | rfl
        · have hle : p0 ≤ L.c0Set7a := Classical.byContradiction fun _ =>
            hfl.1 ⟨by omega, Classical.byContradiction fun _ => by
              have := h0w2b (by omega)
              omega⟩
          simp [hle]
        · simp [show p0 ≤ L.c0Set7b by omega]
      · have hle : p2 ≤ L.c2Push3 := Classical.byContradiction fun _ => ha (by
          dsimp only [Kahn4Run.expectedFifo]
          rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
          change ∃ rest,
            List.drop (if L.c3Pop3 < p3 then 1 else 0)
              (if L.c2Push3 < p2 then [canonicalHaltCmd] else []) = canonicalHaltCmd :: rest
          exact bcast_pop_nonempty (by omega) (by omega))
        simp [h, hle]
    · exact .inl (by omega)
  exact bcast_deadlock_absurd L hord p0 p1 p2 p3 hok
    (by simpa [Kahn4Run.vecRem, bcastRun, BcastLayout.lenOf, Vec4.get] using hpos) h0 h1 h2 h3

/-- **Complete `Kahn4RunValid` Certificate for ALL 4 Broadcast Families (16 Binaries).** -/
theorem bcastRunValid (fam : MlDsa4BioBroadcastFam) : Kahn4RunValid (bcastRun fam) :=
  { bounds := fun c =>
      ⟨by have h := (mldsa4Bio_layout_cert (.broadcast fam c)).1
          dsimp [bcastRun, MlDsa4BioBinary.image] at h ⊢
          omega,
       (bcast_cert_spec fam c).choose_spec.choose_spec.2.2.2.2.2.1⟩
    traceSome := fun c =>
      let ⟨sf, recs, htr, _⟩ := bcast_cert_spec fam c
      ⟨sf, recs, htr⟩
    endTrapped := fun c => by
      obtain ⟨sf, recs, htr, htrp, _⟩ := bcast_cert_spec fam c
      rw [kahn4_stateAt_end htr]
      exact htrp
    fifoOwner := fun c k hk => by
      rw [bcast_ioAt_eq fam c k hk]
      rcases coreId_cases4 c with rfl | rfl | rfl | rfl
      · rcases expectedIo0_cases (bcastLayout fam) k with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
          ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩ <;>
              simp [he, bcastRun, daisyChainProducer]
      · rcases expectedIo1_cases (bcastLayout fam) k with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
          ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, he | he⟩ <;>
            simp [he, bcastRun, daisyChainProducer]
      · rcases expectedIo2_cases (bcastLayout fam) k with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
          ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩ <;>
              simp [he, bcastRun, daisyChainProducer]
      · rcases expectedIo3_cases (bcastLayout fam) k with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
          ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩ <;>
            simp [he, bcastRun, daisyChainProducer]
    popHead := fun p c fid v hok hlt hio => by
      have hfc := bcast_fifo_closed fam p ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1⟩
      rw [bcast_ioAt_eq fam c (p.get c) hlt] at hio
      unfold Kahn4Run.expectedFifo
      rcases coreId_cases4 c with rfl | rfl | rfl | rfl
      · rcases expectedIo0_cases (bcastLayout fam) (p.get 0) with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
          ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩ <;> (
              rw [he] at hio
              cases hio)
        rw [hfc.1, hfc.2.2.2.2.1]
        dsimp only [bcastRun]
        by_cases ha : (bcastLayout fam).c0Pop0 < p.get 0 <;> simp [ha]
      · rcases expectedIo1_cases (bcastLayout fam) (p.get 1) with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
          ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, he | he⟩ <;> (
            rw [he] at hio
            cases hio)
        rw [hfc.2.1, hfc.2.2.2.2.2.1]
        dsimp only [bcastRun]
        by_cases ha : (bcastLayout fam).c0Push1 < p.get 0 <;>
          by_cases hb : (bcastLayout fam).c1Pop1 < p.get 1 <;> simp [ha, hb]
      · rcases expectedIo2_cases (bcastLayout fam) (p.get 2) with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
          ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩ <;> (
              rw [he] at hio
              cases hio)
        rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
        dsimp only [bcastRun]
        by_cases ha : (bcastLayout fam).c1Push2 < p.get 1 <;>
          by_cases hb : (bcastLayout fam).c2Pop2 < p.get 2 <;> simp [ha, hb]
      · rcases expectedIo3_cases (bcastLayout fam) (p.get 3) with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
          ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩ <;> (
              rw [he] at hio
              cases hio)
        rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
        dsimp only [bcastRun]
        by_cases ha : (bcastLayout fam).c2Push3 < p.get 2 <;>
          by_cases hb : (bcastLayout fam).c3Pop3 < p.get 3 <;> simp [ha, hb]
    prodNeCons := mldsa4DaisyChain_wf.2.1
    vecOk0 := by simp [bcastRun, BcastLayout.vecOk, Vec4.get]
    vecOkStep := bcast_vecOk_step fam
    evStep := bcast_evStep fam
    popLePush := fun p fid hok => by
      have hfc := bcast_fifo_closed fam p ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1⟩
      rcases hok with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1p, h2p, h3p, _⟩
      rcases coreId_cases4 fid with rfl | rfl | rfl | rfl
      · rw [hfc.1, hfc.2.2.2.2.1]
        dsimp [bcastRun]
        by_cases ha : (bcastLayout fam).c0Pop0 < p.get 0 <;> simp [ha]
      · rw [hfc.2.1, hfc.2.2.2.2.2.1]
        dsimp [bcastRun]
        by_cases hb : (bcastLayout fam).c1Pop1 < p.get 1 <;> simp [hb, h1p]
      · rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
        dsimp [bcastRun]
        by_cases hb : (bcastLayout fam).c2Pop2 < p.get 2 <;> simp [hb, h2p]
      · rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
        dsimp [bcastRun]
        by_cases hb : (bcastLayout fam).c3Pop3 < p.get 3 <;> simp [hb, h3p]
    progress := bcast_progress fam
    keyUnique := fun c => (bcast_cert_spec fam c).choose_spec.choose_spec.2.2.2.2.2.2.2 }

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
