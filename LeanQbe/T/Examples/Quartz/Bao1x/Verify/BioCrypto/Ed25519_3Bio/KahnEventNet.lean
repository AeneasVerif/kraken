/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnIoEpoch

/-!
# Binary 5-Bit Event-Barrier & Shared-State Slice Engine (`Ed25519_3Bio.KahnEventNet`)

Zero-Kraken-TCB bidirectional event-bit and FIFO-slice lemmas for `BioSharedState`:
1. `evBitsOfFlags`: canonical `BitVec 24` encoding of the 5 point-to-point BIO event bits
   (`ev0..ev4`, masks `1, 2, 4, 8, 16`), with exact set/clr/wait-iff lemmas (`evWait_ne_zero_iff`
   requires only `sh.fifoEvents = {}`, giving BOTH causal-order deduction in `comm_step` AND
   unblockedness in `IoSchedUnblocked`).
2. `FifoSliceInv`: direct `BioSharedState` wrapper over `ListMatchOpt` for all 4 FIFOs, with
   1-step `push`, `pushAny`, `pop`, `readable_imp_lt`, and `writable_of_lt` theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. 5-Bit Binary Event Flags (`ev0..ev4`) & Bidirectional `evWait` Equivalence -/

/-- Canonical 24-bit BIO event register built from 5 single-bit flags `ev0..ev4`. -/
def evBitsOfFlags (f : Fin 5 → Bool) : BitVec 24 :=
  (if f 0 then 1#24 else 0#24) |||
  (if f 1 then 2#24 else 0#24) |||
  (if f 2 then 4#24 else 0#24) |||
  (if f 3 then 8#24 else 0#24) |||
  (if f 4 then 16#24 else 0#24)

/-- 24-bit single-bit event mask for event index `b : Fin 5`. -/
def evMask24 (b : Fin 5) : BitVec 24 := 1#24 <<< b.val

/-- 32-bit single-bit event wait mask for event index `b : Fin 5`. -/
def evMask32 (b : Fin 5) : BitVec 32 := 1#32 <<< b.val

/-- Flip/assign bit `b` in a 5-bit flag vector. -/
def flagSet (f : Fin 5 → Bool) (b : Fin 5) (v : Bool) : Fin 5 → Bool :=
  fun i => if i = b then v else f i

theorem evBitsOfFlags_getLsbD (f : Fin 5 → Bool) (i : Nat) :
    (evBitsOfFlags f).getLsbD i =
      if h : i < 5 then f ⟨i, h⟩ else false := by
  unfold evBitsOfFlags
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;> cases h4 : f 4 <;>
    (by_cases hi : i < 5
     · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
       rcases this with rfl | rfl | rfl | rfl | rfl <;>
         simp [h0, h1, h2, h3, h4]
     · simp only [hi, ↓reduceDIte]
       have hLt : ∀ (x : BitVec 24), x.toNat < 32 → x.getLsbD i = false := fun x hx => by
         rw [BitVec.getLsbD]
         exact Nat.testBit_lt_two_pow
           (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))
       exact hLt _ (by decide))

theorem evBitsOfFlags_zero : evBitsOfFlags (fun _ => false) = 0#24 := by decide

private theorem evMask24_getLsbD (b : Fin 5) (i : Nat) :
    (evMask24 b).getLsbD i = decide (i = b.val) := by
  have hb := b.isLt
  simp only [evMask24, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases hi : i = b.val
  · subst hi
    simp [show b.val < 24 by omega]
  · by_cases hlt : i < 24
    · by_cases hle : b.val ≤ i
      · have hne : i - b.val ≠ 0 := by omega
        simp [hlt, hne, hi]
      · simp [hlt, hle, hi]
    · simp [hlt, hi]

private theorem evMask32_getLsbD (b : Fin 5) (i : Nat) :
    (evMask32 b).getLsbD i = decide (i = b.val) := by
  have hb := b.isLt
  simp only [evMask32, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases hi : i = b.val
  · subst hi
    simp [show b.val < 32 by omega]
  · by_cases hlt : i < 32
    · by_cases hle : b.val ≤ i
      · have hne : i - b.val ≠ 0 := by omega
        simp [hlt, hne, hi]
      · simp [hlt, hle, hi]
    · simp [hlt, hi]

theorem evBitsOfFlags_or_mask (f : Fin 5 → Bool) (b : Fin 5) :
    evBitsOfFlags f ||| evMask24 b = evBitsOfFlags (flagSet f b true) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_or, evBitsOfFlags_getLsbD, evBitsOfFlags_getLsbD, evMask24_getLsbD]
  by_cases hi : i < 5
  · simp only [hi, ↓reduceDIte, flagSet]
    by_cases heq : (⟨i, hi⟩ : Fin 5) = b
    · subst heq
      simp
    · have hne : i ≠ b.val := fun h => heq (Fin.ext h)
      simp [heq, hne]
  · have hne : i ≠ b.val := by have := b.isLt; omega
    simp [hi, hne]

theorem evBitsOfFlags_and_not_mask (f : Fin 5 → Bool) (b : Fin 5) :
    evBitsOfFlags f &&& ~~~evMask24 b = evBitsOfFlags (flagSet f b false) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi24
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, evBitsOfFlags_getLsbD, evBitsOfFlags_getLsbD,
    evMask24_getLsbD]
  by_cases hi : i < 5
  · simp only [hi, ↓reduceDIte, hi24, decide_true, Bool.true_and, flagSet]
    by_cases heq : (⟨i, hi⟩ : Fin 5) = b
    · subst heq
      simp
    · have hne : i ≠ b.val := fun h => heq (Fin.ext h)
      simp [heq, hne]
  · simp [hi]

/-- Exact bidirectional `evWait` characterization: when `sh.eventBits = evBitsOfFlags f`,
`(evMask32 b &&& sh.aggregatedEvents) ≠ 0#32` holds if and only if `f b = true`. -/
theorem evWait_ne_zero_iff (sh : BioSharedState) (f : Fin 5 → Bool) (b : Fin 5)
    (hEv : sh.eventBits = evBitsOfFlags f) :
    (evMask32 b &&& sh.aggregatedEvents) ≠ 0#32 ↔ f b = true := by
  have hAgg : (sh.aggregatedEvents).getLsbD b.val = f b := by
    simp only [BioSharedState.aggregatedEvents, BitVec.getLsbD_append, hEv]
    have h24 : b.val < 24 := Nat.lt_trans b.isLt (by decide)
    simp only [h24, ↓reduceIte, evBitsOfFlags_getLsbD, b.isLt, ↓reduceDIte]
  constructor
  · intro hNe
    by_cases hb : f b = true
    · exact hb
    · exfalso
      apply hNe
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, evMask32_getLsbD]
      by_cases hi : i = b.val
      · subst hi
        rw [hAgg]
        simp [hb]
      · simp [hi]
  · intro hb hZero
    have hBit := congrArg (fun x : BitVec 32 => x.getLsbD b.val) hZero
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, evMask32_getLsbD, hAgg] at hBit
    simp [hb] at hBit

/-! ## 2. Direct `BioSharedState` Stream-Slice Wrappers -/

/-- All 4 BIO FIFOs in `sh` match slices `[nPop f .. nPush f)` of global streams `S f`,
`sh.eventBits = evBitsOfFlags flags`, and `sh.fifoEvents = {}`. -/
def SharedSliceMatch (S : FifoId → List (Option (BitVec 32)))
    (nPop nPush : FifoId → Nat) (flags : Fin 5 → Bool) (sh : BioSharedState) : Prop :=
  (∀ f : FifoId,
    nPop f ≤ nPush f ∧ nPush f ≤ (S f).length ∧
    ListMatchOpt (sh.fifos.get f).entries (((S f).drop (nPop f)).take (nPush f - nPop f))) ∧
  sh.eventBits = evBitsOfFlags flags ∧
  sh.fifoEvents = {}

theorem sharedSliceMatch_eq {S nPop nPush flags} {sh₁ sh₂ : BioSharedState}
    (hEq : SharedCommStateEq sh₁ sh₂)
    (hM : SharedSliceMatch S nPop nPush flags sh₁) :
    SharedSliceMatch S nPop nPush flags sh₂ :=
  ⟨fun f => by rw [← hEq.1]; exact hM.1 f, hEq.2.1 ▸ hM.2.1, hEq.2.2.1 ▸ hM.2.2⟩

theorem sharedSliceMatch_fifo_len {S nPop nPush flags sh}
    (hM : SharedSliceMatch S nPop nPush flags sh) (f : FifoId) :
    (sh.fifos.get f).entries.length = nPush f - nPop f := by
  obtain ⟨hLe, hBound, hOpt⟩ := hM.1 f
  have hL := listMatchOpt_length hOpt
  simp only [List.length_take, List.length_drop] at hL
  omega

theorem sharedSliceMatch_writable {S nPop nPush flags sh}
    (hM : SharedSliceMatch S nPop nPush flags sh) (f : FifoId)
    (hLt : nPush f - nPop f < bioFifoDepth) :
    (sh.fifos.get f).writable = true := by
  simp only [BioFifo.writable, sharedSliceMatch_fifo_len hM f, decide_eq_true_eq]
  exact hLt

theorem sharedSliceMatch_readable {S nPop nPush flags sh}
    (hM : SharedSliceMatch S nPop nPush flags sh) (f : FifoId)
    (hLt : nPop f < nPush f) :
    (sh.fifos.get f).readable = true := by
  have hLen := sharedSliceMatch_fifo_len hM f
  simp only [BioFifo.readable]
  cases hE : (sh.fifos.get f).entries with
  | nil =>
    rw [hE] at hLen
    simp at hLen
    omega
  | cons _ _ => rfl

theorem sharedSliceMatch_push {S nPop nPush flags sh}
    (hM : SharedSliceMatch S nPop nPush flags sh)
    (fid : FifoId) (v : BitVec 32) {o : Option (BitVec 32)}
    (hw : (sh.fifos.get fid).writable = true)
    (hAt : (S fid)[nPush fid]? = some o) (hOpt : OptWordMatch v o) :
    SharedSliceMatch S nPop (fun f => if f = fid then nPush f + 1 else nPush f) flags
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) } := by
  refine ⟨fun f => ?_, hM.2.1, hM.2.2⟩
  by_cases hf : f = fid
  · subst hf
    obtain ⟨hLe, _, hSlice⟩ := hM.1 f
    have hLt : nPush f < (S f).length := Nat.lt_of_not_ge fun hge => by
      rw [List.getElem?_eq_none hge] at hAt
      cases hAt
    simp only [↓reduceIte, Vec4.get_set_same, BioFifo.push, hw]
    exact ⟨by omega, by omega, listMatchOpt_push_slice hSlice hLe hAt hOpt⟩
  · simp only [hf, ↓reduceIte, Vec4.get_set_of_ne _ (Ne.symm hf)]
    exact hM.1 f

theorem sharedSliceMatch_pop {S nPop nPush flags sh}
    (hM : SharedSliceMatch S nPop nPush flags sh)
    (fid : FifoId) (val : BitVec 32)
    (hr : (sh.fifos.get fid).readable = true)
    (hAt : (S fid)[nPop fid]? = some (some val)) :
    (∃ rest, (sh.fifos.get fid).entries = val :: rest) ∧
    SharedSliceMatch S (fun f => if f = fid then nPop f + 1 else nPop f) nPush flags
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } := by
  obtain ⟨hLe, hBound, hSlice⟩ := hM.1 fid
  cases hEnt : (sh.fifos.get fid).entries with
  | nil => simp [BioFifo.readable, hEnt] at hr
  | cons hd tl =>
    rw [hEnt] at hSlice
    obtain ⟨rfl, hLe', hSlice'⟩ := listMatchOpt_pop_slice hSlice hLe hAt
    refine ⟨⟨tl, rfl⟩, fun f => ?_, hM.2.1, hM.2.2⟩
    by_cases hf : f = fid
    · subst hf
      simp only [↓reduceIte, Vec4.get_set_same, BioFifo.pop, hEnt]
      exact ⟨hLe', hBound, hSlice'⟩
    · simp only [hf, ↓reduceIte, Vec4.get_set_of_ne _ (Ne.symm hf)]
      exact hM.1 f

theorem sharedSliceMatch_evSet {S nPop nPush flags sh}
    (hM : SharedSliceMatch S nPop nPush flags sh) (b : Fin 5) :
    SharedSliceMatch S nPop nPush (flagSet flags b true)
      { sh with eventBits := sh.eventBits ||| evMask24 b } :=
  ⟨hM.1, by rw [hM.2.1, evBitsOfFlags_or_mask], hM.2.2⟩

theorem sharedSliceMatch_evClr {S nPop nPush flags sh}
    (hM : SharedSliceMatch S nPop nPush flags sh) (b : Fin 5) :
    SharedSliceMatch S nPop nPush (flagSet flags b false)
      { sh with eventBits := sh.eventBits &&& ~~~evMask24 b } :=
  ⟨hM.1, by rw [hM.2.1, evBitsOfFlags_and_not_mask], hM.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
