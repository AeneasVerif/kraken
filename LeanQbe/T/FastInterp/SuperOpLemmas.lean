/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.SuperOpSpec
public import LeanQbe.T.FastInterp.VMStep
public import LeanQbe.T.FastInterp.VMSuperLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas
import LeanQbe.T.FastInterp.FrameLemmas

/-!
# CFG-Safe Superinstruction Soundness & Generic Composition Lemmas (`SuperOpLemmas`)

Establishes (`<= std3`, zero `sorry`/`unsafe`/`maxHeartbeats`/`native_decide`/`bv_decide`):
1. `computeSuperTargets_complete`, `verifySuperScan_sound`, and `verifySuperWords_sound`:
   decidable validation guarantees no superinstruction ever spans across PC `0`, a function
   entry/end, a jump/branch target, or a `.call` return site.
2. Generic `Acc (Relation.TransGen R)`, 2-step & 3-step `VM.SafeHalts` / `VM.PoolHalts`
   composition soundness theorems (`safeHalts_step2`, `safeHalts_step3`, `poolHalts_step2`,
   `poolHalts_step3`).
3. `@[always_inline]` `withBaseStep` single-step executor for all 28 `BaseKind`s and generic
   step-equivalence theorem `withBaseStep_spec`, plus `execSuperPair`/`execSuperTriple`
   composition executors and specifications.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Target Completeness & Validator Soundness (`verifySuperScan_sound`) -/

/-- Abstract predicate specifying that `pc` may be entered non-sequentially in `P`
(PC `0`, a function entry or end PC, a jump/branch target, or a `.call` return site `i + 1`). -/
@[expose] public def IsSuperTarget (P : Prog) (pc : Nat) : Prop :=
  pc = 0 ∨
  (∃ fn ∈ P.fns, fn.entry.toNat = pc ∨ fn.entry.toNat + fn.codeLen.toNat = pc) ∨
  (∃ (i : Nat) (hi : i < P.code.size) (t : UInt32),
    instrJumpTgt? P.code[i] = some t ∧ t.toNat = pc) ∨
  (∃ (i : Nat) (hi : i < P.code.size), isCallInstr P.code[i] = true ∧ i + 1 = pc)

private theorem markTargetIdx_size (a : Array Bool) (idx : Nat) :
    (markTargetIdx a idx).size = a.size := by
  unfold markTargetIdx
  exact Array.size_setIfInBounds

private theorem markTargetIdx_self {a : Array Bool} {idx : Nat} (h : idx < a.size) :
    (markTargetIdx a idx)[idx]'(by rw [markTargetIdx_size]; exact h) = true := by
  unfold markTargetIdx Array.setIfInBounds
  simp [h]

private theorem markTargetIdx_eq {a : Array Bool} {idx pc : Nat}
    (h : pc < a.size) (heq : idx = pc) :
    (markTargetIdx a idx)[pc]'(by rw [markTargetIdx_size]; exact h) = true := by
  subst heq
  exact markTargetIdx_self h

private theorem markTargetIdx_mono {a : Array Bool} {idx j : Nat}
    (hj : j < a.size) (ha : a[j]'hj = true) :
    (markTargetIdx a idx)[j]'(by rw [markTargetIdx_size]; exact hj) = true := by
  unfold markTargetIdx Array.setIfInBounds
  split
  · next hidx =>
    by_cases heq : j = idx
    · subst heq; simp
    · rw [Array.getElem_set_ne hidx hj (Ne.symm heq)]; exact ha
  · exact ha

private theorem markFnTargets_size (fns : Array FnInfo) (i : Nat) (a : Array Bool) :
    (markFnTargets fns i a).size = a.size := by
  unfold markFnTargets
  split
  · rw [markFnTargets_size, markTargetIdx_size, markTargetIdx_size]
  · rfl
termination_by fns.size - i

private theorem markFnTargets_mono (fns : Array FnInfo) (i : Nat) (a : Array Bool)
    {j : Nat} (hj : j < a.size) (ha : a[j]'hj = true) :
    (markFnTargets fns i a)[j]'(by rw [markFnTargets_size]; exact hj) = true := by
  unfold markFnTargets
  split
  · refine markFnTargets_mono fns (i + 1) _ ?_ ?_
    · rw [markTargetIdx_size, markTargetIdx_size]; exact hj
    · exact markTargetIdx_mono (by rw [markTargetIdx_size]; exact hj)
        (markTargetIdx_mono hj ha)
  · exact ha
termination_by fns.size - i

private theorem markFnTargets_complete (fns : Array FnInfo) (i : Nat) (a : Array Bool)
    {k : Nat} (hk : i ≤ k) (hkb : k < fns.size)
    {pc : Nat} (hpc : pc < a.size)
    (hmatch : (fns[k]'hkb).entry.toNat = pc ∨
      (fns[k]'hkb).entry.toNat + (fns[k]'hkb).codeLen.toNat = pc) :
    (markFnTargets fns i a)[pc]'(by rw [markFnTargets_size]; exact hpc) = true := by
  unfold markFnTargets
  have hi : i < fns.size := Nat.lt_of_le_of_lt hk hkb
  split
  · by_cases heq : k = i
    · subst heq
      have ha1 : (markTargetIdx a fns[k].entry.toNat).size = a.size := markTargetIdx_size _ _
      have ha2 : (markTargetIdx (markTargetIdx a fns[k].entry.toNat)
          (fns[k].entry.toNat + fns[k].codeLen.toNat)).size = a.size := by
        rw [markTargetIdx_size, ha1]
      refine markFnTargets_mono fns (k + 1) _ (ha2 ▸ hpc) ?_
      rcases hmatch with h1 | h2
      · exact markTargetIdx_mono (ha1 ▸ hpc) (markTargetIdx_eq hpc h1)
      · exact markTargetIdx_eq (ha1 ▸ hpc) h2
    · exact markFnTargets_complete fns (i + 1) _ (by omega) hkb
        (by rw [markTargetIdx_size, markTargetIdx_size]; exact hpc) hmatch
  · next hnot => exact absurd hi hnot
termination_by fns.size - i

private theorem markJumpTarget_size (a : Array Bool) (x : Option UInt32) :
    (markJumpTarget a x).size = a.size := by
  unfold markJumpTarget
  cases x <;> simp [markTargetIdx_size]

private theorem markJumpTarget_mono (a : Array Bool) (x : Option UInt32)
    {j : Nat} (hj : j < a.size) (ha : a[j]'hj = true) :
    (markJumpTarget a x)[j]'(by rw [markJumpTarget_size]; exact hj) = true := by
  unfold markJumpTarget
  cases x
  · exact ha
  · exact markTargetIdx_mono hj ha

private theorem markJumpTarget_eq (a : Array Bool) (x : Option UInt32) {t : UInt32}
    (ht : x = some t) {pc : Nat} (hpc : pc < a.size) (heq : t.toNat = pc) :
    (markJumpTarget a x)[pc]'(by rw [markJumpTarget_size]; exact hpc) = true := by
  subst ht
  unfold markJumpTarget
  exact markTargetIdx_eq hpc heq

private theorem stepCall_size (b : Bool) (idx : Nat) (a : Array Bool) :
    (if b = true then markTargetIdx a idx else a).size = a.size := by
  cases b <;> simp [markTargetIdx_size]

private theorem stepCall_mono (b : Bool) (idx : Nat) (a : Array Bool)
    {j : Nat} (hj : j < a.size) (ha : a[j]'hj = true) :
    (if b = true then markTargetIdx a idx else a)[j]'(by
      rw [stepCall_size]; exact hj) = true := by
  cases b
  · exact ha
  · exact markTargetIdx_mono hj ha

private theorem stepCall_eq (b : Bool) (idx : Nat) (a : Array Bool)
    (hb : b = true) {pc : Nat} (hpc : pc < a.size) (heq : idx = pc) :
    (if b = true then markTargetIdx a idx else a)[pc]'(by
      rw [stepCall_size]; exact hpc) = true := by
  subst hb
  exact markTargetIdx_eq hpc heq

private theorem markCodeTargets_size (code : Array Instr) (i : Nat) (a : Array Bool) :
    (markCodeTargets code i a).size = a.size := by
  unfold markCodeTargets
  split
  · dsimp only
    rw [markCodeTargets_size, stepCall_size, markJumpTarget_size]
  · rfl
termination_by code.size - i

private theorem markCodeTargets_mono (code : Array Instr) (i : Nat) (a : Array Bool)
    {j : Nat} (hj : j < a.size) (ha : a[j]'hj = true) :
    (markCodeTargets code i a)[j]'(by rw [markCodeTargets_size]; exact hj) = true := by
  unfold markCodeTargets
  split
  · next hi =>
    dsimp only
    refine markCodeTargets_mono code (i + 1) _
      (by rw [stepCall_size, markJumpTarget_size]; exact hj) ?_
    exact stepCall_mono (isCallInstr code[i]) (i + 1) _
      (by rw [markJumpTarget_size]; exact hj)
      (markJumpTarget_mono a (instrJumpTgt? code[i]) hj ha)
  · exact ha
termination_by code.size - i

private theorem markCodeTargets_jump (code : Array Instr) (i : Nat) (a : Array Bool)
    {k : Nat} (hk : i ≤ k) (hkb : k < code.size) {t : UInt32}
    (ht : instrJumpTgt? (code[k]'hkb) = some t) {pc : Nat} (hpc : pc < a.size)
    (heqPc : t.toNat = pc) :
    (markCodeTargets code i a)[pc]'(by rw [markCodeTargets_size]; exact hpc) = true := by
  unfold markCodeTargets
  have hi : i < code.size := Nat.lt_of_le_of_lt hk hkb
  split
  · by_cases heq : k = i
    · subst heq
      dsimp only
      refine markCodeTargets_mono code (k + 1) _
        (by rw [stepCall_size, markJumpTarget_size]; exact hpc) ?_
      exact stepCall_mono (isCallInstr code[k]) (k + 1) _
        (by rw [markJumpTarget_size]; exact hpc)
        (markJumpTarget_eq a (instrJumpTgt? code[k]) ht hpc heqPc)
    · dsimp only
      exact markCodeTargets_jump code (i + 1) _ (by omega) hkb ht
        (by rw [stepCall_size, markJumpTarget_size]; exact hpc) heqPc
  · next hnot => exact absurd hi hnot
termination_by code.size - i

private theorem markCodeTargets_call (code : Array Instr) (i : Nat) (a : Array Bool)
    {k : Nat} (hk : i ≤ k) (hkb : k < code.size)
    (hcall : isCallInstr (code[k]'hkb) = true) {pc : Nat} (hpc : pc < a.size)
    (heqPc : k + 1 = pc) :
    (markCodeTargets code i a)[pc]'(by rw [markCodeTargets_size]; exact hpc) = true := by
  unfold markCodeTargets
  have hi : i < code.size := Nat.lt_of_le_of_lt hk hkb
  split
  · by_cases heq : k = i
    · subst heq
      dsimp only
      refine markCodeTargets_mono code (k + 1) _
        (by rw [stepCall_size, markJumpTarget_size]; exact hpc) ?_
      exact stepCall_eq (isCallInstr code[k]) (k + 1) _ hcall
        (by rw [markJumpTarget_size]; exact hpc) heqPc
    · dsimp only
      exact markCodeTargets_call code (i + 1) _ (by omega) hkb hcall
        (by rw [stepCall_size, markJumpTarget_size]; exact hpc) heqPc
  · next hnot => exact absurd hi hnot
termination_by code.size - i

/-- Exact length invariant of `computeSuperTargets`. -/
public theorem computeSuperTargets_size (P : Prog) :
    (computeSuperTargets P).size = P.code.size := by
  unfold computeSuperTargets
  rw [markCodeTargets_size, markFnTargets_size, markTargetIdx_size, Array.size_replicate]

/-- Completeness of `computeSuperTargets`: every `IsSuperTarget P pc` is marked `true`. -/
public theorem computeSuperTargets_complete {P : Prog} {pc : Nat} (hpc : pc < P.code.size)
    (ht : IsSuperTarget P pc) :
    (computeSuperTargets P)[pc]'(computeSuperTargets_size P ▸ hpc) = true := by
  unfold computeSuperTargets
  have ha0 : (markTargetIdx (Array.replicate P.code.size false) 0).size = P.code.size := by
    rw [markTargetIdx_size, Array.size_replicate]
  have ha1 : (markFnTargets P.fns 0 (markTargetIdx (Array.replicate P.code.size false) 0)).size =
      P.code.size := by
    rw [markFnTargets_size, ha0]
  rcases ht with h0 | ⟨fn, hfnMem, hfnPc⟩ | ⟨i, hi, t, hjt, htPc⟩ | ⟨i, hi, hcall, hcPc⟩
  · subst h0
    apply markCodeTargets_mono
    apply markFnTargets_mono _ _ _ (by rw [ha0]; exact hpc)
    exact markTargetIdx_self (by rw [Array.size_replicate]; exact hpc)
  · obtain ⟨k, hk, hget⟩ := Array.mem_iff_getElem.mp hfnMem
    apply markCodeTargets_mono
    exact markFnTargets_complete P.fns 0 _ (Nat.zero_le k) hk (by rw [ha0]; exact hpc)
      (by rw [hget]; exact hfnPc)
  · exact markCodeTargets_jump P.code 0 _ (Nat.zero_le i) hi hjt (by rw [ha1]; exact hpc) htPc
  · exact markCodeTargets_call P.code 0 _ (Nat.zero_le i) hi hcall (by rw [ha1]; exact hpc) hcPc

private theorem verifyScanLoop_spec (P : Prog) (tgts : Array Bool) (plan : Array UInt8)
    (hp : plan.size = P.code.size) (ht : tgts.size = P.code.size) :
    ∀ i : Nat, verifyScanLoop P tgts plan hp ht i = true →
      ∀ pc : Nat, i ≤ pc → (hpc : pc < P.code.size) →
        (plan[pc]'(hp ▸ hpc)).toNat ≠ 0 →
        ∃ (sid : Nat) (hs : sid < superTable.size),
          sid = (plan[pc]'(hp ▸ hpc)).toNat - 1 ∧
          match (superTable[sid]'hs).shape with
          | .pair k1 k2 =>
            ∃ (h1 : pc + 1 < P.code.size),
              tgts[pc + 1]'(ht ▸ h1) = false ∧
              plan[pc + 1]'(hp ▸ h1) = 0 ∧
              k1.isFallthrough = true ∧
              baseKindOf? (P.code[pc]'hpc) = some k1 ∧
              baseKindOf? (P.code[pc + 1]'h1) = some k2
          | .triple k1 k2 k3 =>
            ∃ (h2 : pc + 2 < P.code.size),
              tgts[pc + 1]'(ht ▸ (by omega)) = false ∧
              tgts[pc + 2]'(ht ▸ h2) = false ∧
              plan[pc + 1]'(hp ▸ (by omega)) = 0 ∧
              plan[pc + 2]'(hp ▸ h2) = 0 ∧
              k1.isFallthrough = true ∧
              k2.isFallthrough = true ∧
              baseKindOf? (P.code[pc]'hpc) = some k1 ∧
              baseKindOf? (P.code[pc + 1]'(by omega)) = some k2 ∧
              baseKindOf? (P.code[pc + 2]'h2) = some k3
  | i, hloop, pc, hipc, hpc, hnz => by
    unfold verifyScanLoop at hloop
    have hi : i < P.code.size := Nat.lt_of_le_of_lt hipc hpc
    split at hloop
    · simp only [Bool.and_eq_true] at hloop
      by_cases heq : pc = i
      · subst heq
        split at hloop
        · next hz => exact absurd (beq_iff_eq.mp hz) hnz
        · cases htab : superTable[(plan[pc]'(hp ▸ hpc)).toNat - 1]? with
          | none => rw [htab] at hloop; cases hloop.1
          | some desc =>
            rw [htab] at hloop
            dsimp only at hloop
            have hlt : (plan[pc]'(hp ▸ hpc)).toNat - 1 < superTable.size :=
              (Array.getElem?_eq_some_iff.mp htab).1
            have hdeq : superTable[(plan[pc]'(hp ▸ hpc)).toNat - 1]'hlt = desc :=
              (Array.getElem?_eq_some_iff.mp htab).2
            refine ⟨(plan[pc]'(hp ▸ hpc)).toNat - 1, hlt, rfl, ?_⟩
            rw [hdeq]
            cases hsh : desc.shape with
            | pair k1 k2 =>
              rw [hsh] at hloop
              dsimp only at hloop
              split at hloop
              · next h1 =>
                have hok := hloop.1
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
                exact ⟨h1, hok.1.1.1.1.1, hok.1.1.1.1.2, hok.1.1.1.2, hok.1.1.2, hok.1.2⟩
              · cases hloop.1
            | triple k1 k2 k3 =>
              rw [hsh] at hloop
              dsimp only at hloop
              split at hloop
              · next h2 =>
                have hok := hloop.1
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
                exact ⟨h2, hok.1.1.1.1.1.1.1.1.1, hok.1.1.1.1.1.1.1.1.2,
                  hok.1.1.1.1.1.1.1.2, hok.1.1.1.1.1.1.2, hok.1.1.1.1.1.2,
                  hok.1.1.1.1.2, hok.1.1.1.2, hok.1.1.2, hok.1.2⟩
              · cases hloop.1
      · exact verifyScanLoop_spec P tgts plan hp ht (i + 1) hloop.2 pc (by omega) hpc hnz
    · next hnot => exact absurd hi hnot
termination_by i => P.code.size - i

/-- Size equality implied by `verifySuperScan`. -/
public theorem verifySuperScan_size {P : Prog} {plan : Array UInt8}
    (h : verifySuperScan P plan = true) :
    plan.size = P.code.size := by
  unfold verifySuperScan at h
  dsimp only at h
  split at h
  · assumption
  · cases h

private theorem verifySuperScan_loop {P : Prog} {plan : Array UInt8}
    (h : verifySuperScan P plan = true) :
    verifyScanLoop P (computeSuperTargets P) plan
      (verifySuperScan_size h) (computeSuperTargets_size P) 0 = true := by
  have hp := verifySuperScan_size h
  have ht := computeSuperTargets_size P
  unfold verifySuperScan at h
  dsimp only at h
  rw [dite_eq_left hp, dite_eq_left ht] at h
  exact h

/-- Soundness of `verifySuperScan`: any validated scan plan has `plan.size = P.code.size`, fuses
only matching `BaseKind` windows with `isFallthrough = true` for all non-final slots, never fuses
across any `IsSuperTarget P` (`0`, fn entry/end, branch/jump target, or call return site), and
keeps interior `plan` slots unmarked (`0`). -/
public theorem verifySuperScan_sound {P : Prog} {plan : Array UInt8}
    (h : verifySuperScan P plan = true) :
    plan.size = P.code.size ∧
      ∀ (pc : Nat) (hpc : pc < P.code.size),
        (plan[pc]'(verifySuperScan_size h ▸ hpc)).toNat ≠ 0 →
        ∃ (sid : Nat) (hs : sid < superTable.size),
          sid = (plan[pc]'(verifySuperScan_size h ▸ hpc)).toNat - 1 ∧
          match (superTable[sid]'hs).shape with
          | .pair k1 k2 =>
            ∃ (h1 : pc + 1 < P.code.size),
              ¬ IsSuperTarget P (pc + 1) ∧
              plan[pc + 1]'(by have := verifySuperScan_size h; omega) = 0 ∧
              k1.isFallthrough = true ∧
              baseKindOf? (P.code[pc]'hpc) = some k1 ∧
              baseKindOf? (P.code[pc + 1]'h1) = some k2
          | .triple k1 k2 k3 =>
            ∃ (h2 : pc + 2 < P.code.size),
              ¬ IsSuperTarget P (pc + 1) ∧
              ¬ IsSuperTarget P (pc + 2) ∧
              plan[pc + 1]'(by have := verifySuperScan_size h; omega) = 0 ∧
              plan[pc + 2]'(by have := verifySuperScan_size h; omega) = 0 ∧
              k1.isFallthrough = true ∧
              k2.isFallthrough = true ∧
              baseKindOf? (P.code[pc]'hpc) = some k1 ∧
              baseKindOf? (P.code[pc + 1]'(by omega)) = some k2 ∧
              baseKindOf? (P.code[pc + 2]'h2) = some k3 := by
  have hp := verifySuperScan_size h
  have ht := computeSuperTargets_size P
  have hloop := verifySuperScan_loop h
  refine ⟨hp, fun pc hpc hnz => ?_⟩
  obtain ⟨sid, hs, hsid, hm⟩ :=
    verifyScanLoop_spec P (computeSuperTargets P) plan hp ht 0 hloop pc (Nat.zero_le _) hpc hnz
  refine ⟨sid, hs, hsid, ?_⟩
  cases hsh : (superTable[sid]'hs).shape with
  | pair k1 k2 =>
    rw [hsh] at hm
    obtain ⟨h1, ht1, hp1, hft1, hk1, hk2⟩ := hm
    refine ⟨h1, fun hit => ?_, hp1, hft1, hk1, hk2⟩
    have hcomp := computeSuperTargets_complete h1 hit
    rw [ht1] at hcomp; cases hcomp
  | triple k1 k2 k3 =>
    rw [hsh] at hm
    obtain ⟨h2, ht1, ht2, hp1, hp2, hft1, hft2, hk1, hk2, hk3⟩ := hm
    refine ⟨h2, fun hit1 => ?_, fun hit2 => ?_, hp1, hp2, hft1, hft2, hk1, hk2, hk3⟩
    · have hcomp := computeSuperTargets_complete (by omega : pc + 1 < P.code.size) hit1
      rw [ht1] at hcomp; cases hcomp
    · have hcomp := computeSuperTargets_complete h2 hit2
      rw [ht2] at hcomp; cases hcomp

private theorem verifySuperWordsLoop_spec (P : Prog) (tgts : Array Bool) (words : ByteArray)
    (ht : tgts.size = P.code.size) (hw : words.size = P.code.size * 8) :
    ∀ i : Nat, verifySuperWordsLoop P tgts words ht hw i = true →
      ∀ pc : Nat, i ≤ pc → (hpc : pc < P.code.size) →
        ∀ desc : SuperDesc, superDescOfOp? (words[pc * 8]'(by omega)) = some desc →
        match desc.shape with
        | .pair _ k2 =>
          ∃ (h1 : pc + 1 < P.code.size),
            tgts[pc + 1]'(ht ▸ h1) = false ∧
            words[(pc + 1) * 8]'(by omega) = k2.opcode ∧
            checkSuperChainPairWords desc.chain words pc (by omega) = true
        | .triple _ k2 k3 =>
          ∃ (h2 : pc + 2 < P.code.size),
            tgts[pc + 1]'(ht ▸ (by omega)) = false ∧
            tgts[pc + 2]'(ht ▸ h2) = false ∧
            words[(pc + 1) * 8]'(by omega) = k2.opcode ∧
            words[(pc + 2) * 8]'(by omega) = k3.opcode ∧
            checkSuperChainTripleWords desc.chain words pc (by omega) = true
  | i, hloop, pc, hipc, hpc, desc, hdesc => by
    unfold verifySuperWordsLoop at hloop
    have hi : i < P.code.size := Nat.lt_of_le_of_lt hipc hpc
    split at hloop
    · simp only [Bool.and_eq_true] at hloop
      by_cases heq : pc = i
      · subst heq
        rw [hdesc] at hloop
        dsimp only at hloop
        cases hsh : desc.shape with
        | pair k1 k2 =>
          rw [hsh] at hloop
          dsimp only at hloop
          split at hloop
          · next h1 =>
            have hok := hloop.1
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
            exact ⟨h1, hok.1.1, hok.1.2, hok.2⟩
          · cases hloop.1
        | triple k1 k2 k3 =>
          rw [hsh] at hloop
          dsimp only at hloop
          split at hloop
          · next h2 =>
            have hok := hloop.1
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
            exact ⟨h2, hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩
          · cases hloop.1
      · exact verifySuperWordsLoop_spec P tgts words ht hw (i + 1) hloop.2 pc (by omega) hpc
          desc hdesc
    · next hnot => exact absurd hi hnot
termination_by i => P.code.size - i

/-- Size equality implied by `verifySuperWords`. -/
public theorem verifySuperWords_size {P : Prog} {words : ByteArray}
    (h : verifySuperWords P words = true) :
    words.size = P.code.size * 8 := by
  unfold verifySuperWords at h
  dsimp only at h
  split at h
  · split at h
    · assumption
    · cases h
  · cases h

private theorem verifySuperWords_loop {P : Prog} {words : ByteArray}
    (h : verifySuperWords P words = true) :
    verifySuperWordsLoop P (computeSuperTargets P) words
      (computeSuperTargets_size P) (verifySuperWords_size h) 0 = true := by
  have ht := computeSuperTargets_size P
  have hw := verifySuperWords_size h
  unfold verifySuperWords at h
  dsimp only at h
  rw [dite_eq_left ht, dite_eq_left hw] at h
  exact h

/-- Soundness of byte-level `verifySuperWords`: every super opcode byte in `words` stays in
bounds, never crosses `IsSuperTarget P`, has fallthrough non-final `BaseKind`s, and is followed
by the exact `BaseKind.opcode` bytes for its tail components. -/
public theorem verifySuperWords_sound {P : Prog} {words : ByteArray}
    (h : verifySuperWords P words = true) :
    words.size = P.code.size * 8 ∧
      ∀ (pc : Nat) (hpc : pc < P.code.size) (desc : SuperDesc),
        superDescOfOp? (words[pc * 8]'(by
          have := verifySuperWords_size h; omega)) = some desc →
        match desc.shape with
        | .pair k1 k2 =>
          ∃ (h1 : pc + 1 < P.code.size),
            ¬ IsSuperTarget P (pc + 1) ∧
            k1.isFallthrough = true ∧
            words[(pc + 1) * 8]'(by
              have := verifySuperWords_size h; omega) = k2.opcode
        | .triple k1 k2 k3 =>
          ∃ (h2 : pc + 2 < P.code.size),
            ¬ IsSuperTarget P (pc + 1) ∧
            ¬ IsSuperTarget P (pc + 2) ∧
            k1.isFallthrough = true ∧
            k2.isFallthrough = true ∧
            words[(pc + 1) * 8]'(by
              have := verifySuperWords_size h; omega) = k2.opcode ∧
            words[(pc + 2) * 8]'(by
              have := verifySuperWords_size h; omega) = k3.opcode := by
  have ht := computeSuperTargets_size P
  have hw := verifySuperWords_size h
  have hloop := verifySuperWords_loop h
  refine ⟨hw, fun pc hpc desc hdesc => ?_⟩
  have hm :=
    verifySuperWordsLoop_spec P (computeSuperTargets P) words ht hw 0 hloop
      pc (Nat.zero_le _) hpc desc hdesc
  have hwf : match desc.shape with
      | .pair k1 _ => k1.isFallthrough = true
      | .triple k1 k2 _ => k1.isFallthrough = true ∧ k2.isFallthrough = true := by
    unfold superDescOfOp? at hdesc
    cases hidx : superIdxOfOp? (words[pc * 8]'(by omega)) with
    | none => rw [hidx] at hdesc; cases hdesc
    | some sid =>
      rw [hidx] at hdesc
      obtain ⟨hs, _⟩ := superIdxOfOp?_spec hidx
      have hd : superTable[sid]'hs = desc := by
        simpa [Array.getElem?_eq_getElem hs] using hdesc
      have hall := List.all_eq_true.mp superTable_wf.2 sid (List.mem_range.mpr hs)
      rw [Array.getElem?_eq_getElem hs] at hall
      dsimp only at hall
      rw [hd] at hall
      simp only [Bool.and_eq_true] at hall
      cases hsh : desc.shape with
      | pair k1 k2 =>
        rw [hsh] at hall
        exact hall.2
      | triple k1 k2 k3 =>
        rw [hsh] at hall
        rw [Bool.and_eq_true] at hall
        exact hall.2
  cases hsh : desc.shape with
  | pair k1 k2 =>
    rw [hsh] at hm hwf
    obtain ⟨h1, ht1, hw1, _⟩ := hm
    refine ⟨h1, fun hit => ?_, hwf, hw1⟩
    have hcomp := computeSuperTargets_complete h1 hit
    rw [ht1] at hcomp; cases hcomp
  | triple k1 k2 k3 =>
    rw [hsh] at hm hwf
    obtain ⟨h2, ht1, ht2, hw1, hw2, _⟩ := hm
    refine ⟨h2, fun hit1 => ?_, fun hit2 => ?_, hwf.1, hwf.2, hw1, hw2⟩
    · have hcomp := computeSuperTargets_complete (by omega : pc + 1 < P.code.size) hit1
      rw [ht1] at hcomp; cases hcomp
    · have hcomp := computeSuperTargets_complete h2 hit2
      rw [ht2] at hcomp; cases hcomp

/-- Extract the byte-level `SuperChain` register-chaining proof for any validated superop site. -/
public theorem verifySuperWords_chain_sound {P : Prog} {words : ByteArray}
    (h : verifySuperWords P words = true)
    {pc : Nat} (hpc : pc < P.code.size) {desc : SuperDesc}
    (hdesc : superDescOfOp?
      (words[pc * 8]'(by have := verifySuperWords_size h; omega)) = some desc) :
    match desc.shape with
    | .pair _ _ =>
      ∃ (_ : pc + 1 < P.code.size),
        checkSuperChainPairWords desc.chain words pc
          (by have := verifySuperWords_size h; omega) = true
    | .triple _ _ _ =>
      ∃ (_ : pc + 2 < P.code.size),
        checkSuperChainTripleWords desc.chain words pc
          (by have := verifySuperWords_size h; omega) = true := by
  have ht := computeSuperTargets_size P
  have hw := verifySuperWords_size h
  have hloop := verifySuperWords_loop h
  have hm :=
    verifySuperWordsLoop_spec P (computeSuperTargets P) words ht hw 0 hloop
      pc (Nat.zero_le _) hpc desc hdesc
  cases hsh : desc.shape with
  | pair k1 k2 =>
    rw [hsh] at hm
    obtain ⟨h1, _, _, hch⟩ := hm
    exact ⟨h1, hch⟩
  | triple k1 k2 k3 =>
    rw [hsh] at hm
    obtain ⟨h2, _, _, _, _, hch⟩ := hm
    exact ⟨h2, hch⟩

/-! ## 2. `Acc (Relation.TransGen R)` & Multi-Step VM Composition Lemmas -/

/-- Well-founded accessibility lifts cleanly from `R` to its transitive closure `TransGen R`,
allowing 2-step and 3-step superinstruction transitions in well-founded loops. -/
public theorem acc_transGen {α : Type} {R : α → α → Prop} {x : α} (h : Acc R x) :
    Acc (Relation.TransGen R) x := by
  induction h with
  | intro x _ ih =>
    exact Acc.intro x fun y hy => by
      cases hy with
      | single hxy => exact ih y hxy
      | tail hyz hzx => exact (ih _ hzx).inv hyz

/-- Unfold one `.next` step of `VM.SafeHaltsIn`, returning the exact predecessor step count. -/
public theorem safeHaltsIn_step_pred {P : Prog} {n : Nat} {s s' : VM.State}
    (hn : VM.SafeHaltsIn P n s) (hs : VM.SafeStep P s)
    (hstep : VM.stepSafe P s hs = .next s') :
    ∃ m, n = m + 1 ∧ VM.SafeHaltsIn P m s' := by
  cases hn with
  | zero _ hdone =>
    obtain ⟨rs, mem', hd⟩ := hdone
    rw [show VM.stepSafe P s hs = VM.stepSafe P s (by assumption) from rfl] at hstep
    rw [hd] at hstep; cases hstep
  | succ hs0 hnext =>
    exact ⟨_, rfl, hnext s' hstep⟩

/-- Multi-step `VM.runSafeSlow` congruence across one `.next` step. -/
public theorem runSafeSlow_next_eq {P : Prog} {s s' : VM.State}
    (hs : VM.SafeHalts P s) (hs' : VM.SafeHalts P s')
    (hstep : VM.stepSafe P s hs.safeStep = .next s') :
    VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount hs' =
    VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hs := by
  cases s' with
  | mk pc2 hi2 mem2 stk2 rc2 =>
    conv => rhs; rw [VM.runSafeSlow]
    dsimp only
    split
    · next rs2 mem2 heq => rw [heq] at hstep; cases hstep
    · next pc3 hi3 mem3 stk3 rc3 heq =>
      have hsame : (⟨pc3, hi3, mem3, stk3, rc3⟩ : VM.State) = ⟨pc2, hi2, mem2, stk2, rc2⟩ := by
        have h : VM.StepOut.next ⟨pc3, hi3, mem3, stk3, rc3⟩ =
            .next ⟨pc2, hi2, mem2, stk2, rc2⟩ := heq.symm.trans hstep
        cases h; rfl
      cases hsame; rfl

/-- Generic 2-step `VM.SafeHalts` composition theorem. -/
public theorem safeHalts_step2 {P : Prog} {n : Nat} {s0 s1 s2 : VM.State}
    (hn : VM.SafeHaltsIn P n s0)
    (hs0 : VM.SafeStep P s0) (h1 : VM.stepSafe P s0 hs0 = .next s1)
    (hs1 : VM.SafeStep P s1) (h2 : VM.stepSafe P s1 hs1 = .next s2) :
    ∃ (m : Nat) (hs2 : VM.SafeHalts P s2),
      n = m + 2 ∧ VM.SafeHaltsIn P m s2 ∧
      VM.runSafeSlow P s2.pc s2.hi s2.mem s2.stk s2.retCount hs2 =
        VM.runSafeSlow P s0.pc s0.hi s0.mem s0.stk s0.retCount ⟨n, hn⟩ := by
  obtain ⟨n1, rfl, hn1⟩ := safeHaltsIn_step_pred hn hs0 h1
  obtain ⟨m, rfl, hm⟩ := safeHaltsIn_step_pred hn1 hs1 h2
  have hS0 : VM.SafeHalts P s0 := ⟨m + 1 + 1, hn⟩
  have hS1 : VM.SafeHalts P s1 := ⟨m + 1, hn1⟩
  have hS2 : VM.SafeHalts P s2 := ⟨m, hm⟩
  refine ⟨m, hS2, rfl, hm, ?_⟩
  exact (runSafeSlow_next_eq hS1 hS2 h2).trans (runSafeSlow_next_eq hS0 hS1 h1)

/-- Generic 3-step `VM.SafeHalts` composition theorem. -/
public theorem safeHalts_step3 {P : Prog} {n : Nat} {s0 s1 s2 s3 : VM.State}
    (hn : VM.SafeHaltsIn P n s0)
    (hs0 : VM.SafeStep P s0) (h1 : VM.stepSafe P s0 hs0 = .next s1)
    (hs1 : VM.SafeStep P s1) (h2 : VM.stepSafe P s1 hs1 = .next s2)
    (hs2 : VM.SafeStep P s2) (h3 : VM.stepSafe P s2 hs2 = .next s3) :
    ∃ (m : Nat) (hs3 : VM.SafeHalts P s3),
      n = m + 3 ∧ VM.SafeHaltsIn P m s3 ∧
      VM.runSafeSlow P s3.pc s3.hi s3.mem s3.stk s3.retCount hs3 =
        VM.runSafeSlow P s0.pc s0.hi s0.mem s0.stk s0.retCount ⟨n, hn⟩ := by
  obtain ⟨n2, hS2, rfl, hn2, hr2⟩ := safeHalts_step2 hn hs0 h1 hs1 h2
  obtain ⟨m, rfl, hm⟩ := safeHaltsIn_step_pred hn2 hs2 h3
  have hS3 : VM.SafeHalts P s3 := ⟨m, hm⟩
  exact ⟨m, hS3, rfl, hm, (runSafeSlow_next_eq hS2 hS3 h3).trans hr2⟩

/-- Unfold one `.next` step of `VM.PoolHaltsIn`. -/
public theorem poolHaltsIn_step_pred {P : Prog} {n : Nat} {c : VM.LoopCfg}
    {pc' : USize} {hi' mem' : ByteArray} {ctl' : VM.CallStk}
    (hn : VM.PoolHaltsIn P n c) (hc : VM.PoolSafe P c)
    (hstep : VM.stepLoop P c hc = .next pc' hi' mem' ctl') :
    ∃ m, n = m + 1 ∧ VM.PoolHaltsIn P m ⟨pc', hi', mem', ctl'⟩ := by
  cases hn with
  | zero _ hdone =>
    obtain ⟨rs, mem0, hd⟩ := hdone
    rw [hd] at hstep; cases hstep
  | succ hc0 hnext =>
    exact ⟨_, rfl, hnext pc' hi' mem' ctl' hstep⟩

/-- Generic 2-step `VM.PoolHalts` composition theorem. -/
public theorem poolHalts_step2 {P : Prog} {n : Nat} {c0 c1 c2 : VM.LoopCfg}
    (hn : VM.PoolHaltsIn P n c0)
    (hc0 : VM.PoolSafe P c0) (h1 : VM.stepLoop P c0 hc0 = .next c1.pc c1.hi c1.mem c1.ctl)
    (hc1 : VM.PoolSafe P c1) (h2 : VM.stepLoop P c1 hc1 = .next c2.pc c2.hi c2.mem c2.ctl) :
    ∃ m, n = m + 2 ∧ VM.PoolHaltsIn P m c2 ∧ VM.PoolHalts P c2 := by
  obtain ⟨n1, rfl, hn1⟩ := poolHaltsIn_step_pred hn hc0 h1
  obtain ⟨m, rfl, hm⟩ := poolHaltsIn_step_pred hn1 hc1 h2
  exact ⟨m, rfl, hm, ⟨m, hm⟩⟩

/-- Generic 3-step `VM.PoolHalts` composition theorem. -/
public theorem poolHalts_step3 {P : Prog} {n : Nat} {c0 c1 c2 c3 : VM.LoopCfg}
    (hn : VM.PoolHaltsIn P n c0)
    (hc0 : VM.PoolSafe P c0) (h1 : VM.stepLoop P c0 hc0 = .next c1.pc c1.hi c1.mem c1.ctl)
    (hc1 : VM.PoolSafe P c1) (h2 : VM.stepLoop P c1 hc1 = .next c2.pc c2.hi c2.mem c2.ctl)
    (hc2 : VM.PoolSafe P c2) (h3 : VM.stepLoop P c2 hc2 = .next c3.pc c3.hi c3.mem c3.ctl) :
    ∃ m, n = m + 3 ∧ VM.PoolHaltsIn P m c3 ∧ VM.PoolHalts P c3 := by
  obtain ⟨n2, rfl, hn2, _⟩ := poolHalts_step2 hn hc0 h1 hc1 h2
  obtain ⟨m, rfl, hm⟩ := poolHaltsIn_step_pred hn2 hc2 h3
  exact ⟨m, rfl, hm, ⟨m, hm⟩⟩

/-! ## 3. Generic `BaseKind` Inline Stepper & Soundness (`withBaseStep`) -/

@[expose, always_inline] public def superSext8 (x : UInt64) : Int64 :=
  ((x <<< (56 : UInt8).toUInt64).toInt64) >>> (56 : UInt8).toUInt64.toInt64

@[expose, always_inline] public def superSext8Cmp (a b : UInt64) : Bool :=
  superSext8 b ≤ superSext8 a

/-- `VM.InstrSafe` of any `decodeBaseWord k` does not depend on `pc`, `stk`, or `retCount`. -/
public theorem instrSafe_decodeBaseWord_irrel {P : Prog} (k : BaseKind)
    (w : ByteArray) (o : USize) (hf : o.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit)
    (pc1 pc2 : USize) (hi mem : ByteArray)
    (stk1 stk2 : List VM.SavedFrame) (rc1 rc2 : UInt16)
    (h : VM.InstrSafe P ⟨pc1, hi, mem, stk1, rc1⟩ (decodeBaseWord k w o hf hz)) :
    VM.InstrSafe P ⟨pc2, hi, mem, stk2, rc2⟩ (decodeBaseWord k w o hf hz) := by
  cases k <;> exact h

/-- Empty-pool invariant proof used for pure `InstrSafe` reasoning (`0` runtime cost). -/
public theorem superNilPoolOk : VM.PoolOk ([] : List ByteArray) := fun _ hx => by cases hx

public theorem superSet_lt_usize (hi : ByteArray) (s : Slot) (v : UInt64)
    (hs : Frame.SlotOk hi s) (hhi : hi.size < USize.size) :
    (Frame.set hi s v hs hhi).size < USize.size := by
  rw [Frame.set_size]; exact hhi

private theorem u32_toUInt64_and_ffffffff (x : UInt32) :
    x.toUInt64 &&& 0xffffffff = x.toUInt64 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and, UInt32.toNat_toUInt64,
    show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt]

public theorem superLd4_and_ffffffff (mem : ByteArray) (off : USize)
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    ld4 mem off h hsz &&& 0xffffffff = ld4 mem off h hsz :=
  u32_toUInt64_and_ffffffff _

private theorem u8_toUInt64_and_ff (x : UInt8) :
    x.toUInt64 &&& 0xff = x.toUInt64 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and, UInt8.toNat_toUInt64,
    show (0xff : UInt64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt]

public theorem superLd1_and_ff (mem : ByteArray) (off : USize)
    (h : off.toNat < mem.size) :
    ld1 mem off h &&& 0xff = ld1 mem off h :=
  u8_toUInt64_and_ff _

public theorem superSt1_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat < mem.size) : (st1 mem off v h).size = mem.size := by
  unfold st1 ByteArray.uset ByteArray.size
  exact Array.size_uset _

public theorem superSt4_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    (st4 mem off v h hsz).size = mem.size := by
  unfold st4; exact ByteArray.size_usetUInt32LE mem off v.toUInt32 (by omega)

public theorem superSt8_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 7 < mem.size) (hsz : mem.size < USize.size) :
    (st8 mem off v h hsz).size = mem.size := by
  unfold st8; exact ByteArray.size_usetUInt64LE mem off v (by omega)

public theorem superVmEvalCmp_eq_2 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 2 sh a b = if a < b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq]; by_cases h : a < b <;> simp [evalCmp, evalCmpBool, h]

public theorem superVmEvalCmp_eq_5 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 5 sh a b = if b ≤ a then 1 else 0 := by
  rw [VM.vmEvalCmp_eq]; by_cases h : b ≤ a <;> simp [evalCmp, evalCmpBool, h]

public theorem superVmEvalCmp_eq_sge8 (a b : UInt64) :
    VM.vmEvalCmp 9 56 a b = if superSext8Cmp a b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq]; rfl

public theorem superBaseWord_cmpI_step (P : Prog) (k : BaseKind) (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) (pc : USize)
    (hi mem : ByteArray) (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (oc : CmpCode) (d a : Slot) (imm : UInt64) (sh : UInt8)
    (hk : decodeBaseWord k w o hf hz = .cmpI oc d a imm sh)
    (h : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k w o hf hz))
    (h' : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (.cmpI oc d a imm sh))
    (v : UInt64)
    (hv : VM.vmEvalCmp oc sh (Frame.get hi a h'.2 hhi) imm = v) :
    VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord k w o hf hz) h =
      .next (pc + 1) (Frame.set hi d v h'.1 hhi) mem ⟨[], [], 0, 0⟩ := by
  rw [← hv]; clear hv v
  revert h
  rw [hk]
  intro h
  rfl

public theorem usize_add_one_add_one (pc : USize) : (pc + 1) + 1 = pc + 2 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hone : (1 : USize) + 1 = 2 := by
    apply USize.toNat.inj
    have h1_lt : 1 < 2 ^ System.Platform.numBits := by omega
    have h2_lt : 2 < 2 ^ System.Platform.numBits := by omega
    have h1 : (1 : USize).toNat = 1 := by
      change 1 % USize.size = 1
      exact Nat.mod_eq_of_lt (by simpa [USize.size] using h1_lt)
    have h2 : (2 : USize).toNat = 2 := by
      change 2 % USize.size = 2
      exact Nat.mod_eq_of_lt (by simpa [USize.size] using h2_lt)
    rw [USize.toNat_add, h1, h2]
    change 2 % USize.size = 2
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using h2_lt)
  rw [USize.add_assoc, hone]

/-- Single-step `@[always_inline]` CPS executor for all 28 `BaseKind`s, passing erased
step-equality and fallthrough-PC proofs to `cont` so pair/triple compositions chain cleanly
with zero runtime overhead. -/
@[expose, always_inline] public def withBaseStep {α : Type} (P : Prog) (k : BaseKind)
    (w : @& ByteArray) (o : USize) (hf : o.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit)
    (pc : USize) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (h : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k w o hf hz))
    (cont : (pc' : USize) → (hi' mem' : ByteArray) →
      (hhi' : hi'.size < USize.size) → (hmem' : mem'.size < USize.size) →
      (k.isFallthrough = true → pc' = pc + 1) →
      VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun hm => Bool.noConfusion hm) (decodeBaseWord k w o hf hz) h =
        .next pc' hi' mem' ⟨[], [], 0, 0⟩ → α) : α :=
  let s1 := ss1 w o hf hz
  let s2 := ss2 w o hf hz
  let s3 := ss3 w o hf hz
  let imm32 := simm w o hf hz
  match k, h with
  | .jmp, _ =>
    cont (imm32 >>> 3).toUSize hi mem hhi hmem (fun hft => by cases hft) rfl
  | .addM64, h =>
    let v := Frame.get hi s2 h.2.1 hhi + Frame.get hi s3 h.2.2 hhi
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl)
      (by
        dsimp only [decodeBaseWord, VM.stepSafeAux]
        simp only [u64_and_allOnes_eq]
        rfl)
  | .addI64, h =>
    let v := Frame.get hi s2 h.2 hhi + imm32.toUInt64
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl)
      (by
        dsimp only [decodeBaseWord, VM.stepSafeAux]
        simp only [u64_and_allOnes_eq]
        rfl)
  | .jult, h =>
    let c := Frame.get hi s1 h.1 hhi < Frame.get hi s2 h.2 hhi
    cont (if c then (imm32 >>> 3).toUSize else pc + 1) hi mem hhi hmem
      (fun hft => by cases hft) rfl
  | .shlI64, h =>
    let v := Frame.get hi s2 h.2 hhi <<< (sb3 w o hf hz).toUInt64
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl)
      (by
        dsimp only [decodeBaseWord, VM.stepSafeAux]
        simp only [u64_and_allOnes_eq]
        rfl)
  | .ld4x, h =>
    let addr := Frame.get hi s2 h.2.1 hhi + (Frame.get hi s3 h.2.2.1 hhi <<< 2) + imm32.toUInt64
    let v := ld4 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl)
      (by
        dsimp only [decodeBaseWord, VM.stepSafeAux]
        simp only [superLd4_and_ffffffff]
        rfl)
  | .movI32, h =>
    let v := imm32.toUInt64
    cont (pc + 1) (Frame.set hi s1 v h hhi) mem
      (superSet_lt_usize hi s1 v h hhi) hmem (fun _ => rfl) rfl
  | .ld4, h =>
    let addr := Frame.get hi s2 h.2.1 hhi
    let v := ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl)
      (by
        dsimp only [decodeBaseWord, VM.stepSafeAux]
        simp only [superLd4_and_ffffffff]
        rfl)
  | .ld8, h =>
    let addr := Frame.get hi s2 h.2.1 hhi
    let v := ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl)
      (by
        dsimp only [decodeBaseWord, VM.stepSafeAux]
        simp only [u64_and_allOnes_eq]
        rfl)
  | .jnz, h =>
    let c := Frame.get hi s1 h hhi != 0
    cont (if c then (imm32 >>> 3).toUSize else pc + 1) hi mem hhi hmem
      (fun hft => by cases hft) rfl
  | .st4, h =>
    let vv := Frame.get hi s1 h.1 hhi
    let addr := Frame.get hi s2 h.2.1 hhi
    let mem' := st4 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem
    cont (pc + 1) hi mem' hhi
      (superSt4_size mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem ▸ hmem)
      (fun _ => rfl)
      (by
        dsimp only [decodeBaseWord, VM.stepSafeAux]
        simp only [Bool.false_eq_true, ↓reduceDIte]
        rfl)
  | .jeqI8, h =>
    let c := Frame.get hi s1 h hhi == (sb2 w o hf hz).toUInt64
    cont (if c then (imm32 >>> 3).toUSize else pc + 1) hi mem hhi hmem
      (fun hft => by cases hft) rfl
  | .lshrI, h =>
    let v := Frame.get hi s2 h.2 hhi >>> (sb3 w o hf hz).toUInt64
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl) rfl
  | .jneI8, h =>
    let c := Frame.get hi s1 h hhi != (sb2 w o hf hz).toUInt64
    cont (if c then (imm32 >>> 3).toUSize else pc + 1) hi mem hhi hmem
      (fun hft => by cases hft) rfl
  | .addI32, h =>
    let v := (Frame.get hi s2 h.2 hhi + imm32.toUInt64) &&& 0xffffffff
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl) rfl
  | .mov, h =>
    let v := Frame.get hi s2 h.2 hhi
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl) rfl
  | .juge, h =>
    let c := Frame.get hi s2 h.2 hhi ≤ Frame.get hi s1 h.1 hhi
    cont (if c then (imm32 >>> 3).toUSize else pc + 1) hi mem hhi hmem
      (fun hft => by cases hft) rfl
  | .st8, h =>
    let vv := Frame.get hi s1 h.1 hhi
    let addr := Frame.get hi s2 h.2.1 hhi
    let mem' := st8 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem
    cont (pc + 1) hi mem' hhi
      (superSt8_size mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem ▸ hmem)
      (fun _ => rfl)
      (by
        dsimp only [decodeBaseWord, VM.stepSafeAux]
        simp only [Bool.false_eq_true, ↓reduceDIte]
        rfl)
  | .st1, h =>
    let vv := Frame.get hi s1 h.1 hhi
    let addr := Frame.get hi s2 h.2.1 hhi
    let mem' := st1 mem addr.toUSize vv (h.2.2 hhi h.2.1)
    cont (pc + 1) hi mem' hhi (superSt1_size mem addr.toUSize vv (h.2.2 hhi h.2.1) ▸ hmem)
      (fun _ => rfl) rfl
  | .andI32, h =>
    let v := Frame.get hi s2 h.2 hhi &&& imm32.toUInt64
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl) rfl
  | .ld1x, h =>
    let addr := Frame.get hi s2 h.2.1 hhi + Frame.get hi s3 h.2.2.1 hhi + imm32.toUInt64
    let v := ld1 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1)
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl)
      (by
        dsimp only [decodeBaseWord, VM.stepSafeAux]
        simp only [superLd1_and_ff]
        rfl)
  | .ld1, h =>
    let addr := Frame.get hi s2 h.2.1 hhi
    let v := ld1 mem addr.toUSize (h.2.2 hhi h.2.1)
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl)
      (by
        dsimp only [decodeBaseWord, VM.stepSafeAux]
        simp only [superLd1_and_ff]
        rfl)
  | .cmpIult32, h =>
    let v := if Frame.get hi s2 h.2 hhi < imm32.toUInt64 then 1 else 0
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl)
      (superBaseWord_cmpI_step P .cmpIult32 w o hf hz pc hi mem hmem hhi
        2 s1 s2 imm32.toUInt64 (sb3 w o hf hz) rfl h h v
        (superVmEvalCmp_eq_2 _ _ _))
  | .cmpIuge32, h =>
    let v := if imm32.toUInt64 ≤ Frame.get hi s2 h.2 hhi then 1 else 0
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl)
      (superBaseWord_cmpI_step P .cmpIuge32 w o hf hz pc hi mem hmem hhi
        5 s1 s2 imm32.toUInt64 (sb3 w o hf hz) rfl h h v
        (superVmEvalCmp_eq_5 _ _ _))
  | .cmpIsge8, h =>
    let v := if superSext8Cmp (Frame.get hi s2 h.2 hhi) imm32.toUInt64 then 1 else 0
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl)
      (superBaseWord_cmpI_step P .cmpIsge8 w o hf hz pc hi mem hmem hhi
        9 s1 s2 imm32.toUInt64 56 rfl h h v
        (superVmEvalCmp_eq_sge8 _ _))
  | .or, h =>
    let v := Frame.get hi s2 h.2.1 hhi ||| Frame.get hi s3 h.2.2 hhi
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl) rfl
  | .shlI32, h =>
    let v := (Frame.get hi s2 h.2 hhi <<< (sb3 w o hf hz).toUInt64) &&& 0xffffffff
    cont (pc + 1) (Frame.set hi s1 v h.1 hhi) mem
      (superSet_lt_usize hi s1 v h.1 hhi) hmem (fun _ => rfl) rfl
  | .subb, h =>
    let s4 := ss4 w o hf hz
    let s5 := ss5 w o hf hz
    let va := Frame.get hi s3 h.2.2.1 hhi
    let vb := Frame.get hi s4 h.2.2.2.1 hhi
    let cin : UInt64 := (decide (Frame.get hi s5 h.2.2.2.2 hhi != 0)).toUInt64
    let r1 : UInt64 := (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
    let hi1 := Frame.set hi s1 (va - vb - cin) h.1 hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size hi s1 (va - vb - cin) h.1 hhi
    have hd1 : Frame.SlotOk hi1 s2 := by unfold Frame.SlotOk; rw [hsz1]; exact h.2.1
    have hhi1 : hi1.size < USize.size := superSet_lt_usize hi s1 (va - vb - cin) h.1 hhi
    let hi2 := Frame.set hi1 s2 r1 hd1 hhi1
    cont (pc + 1) hi2 mem (superSet_lt_usize hi1 s2 r1 hd1 hhi1) hmem
      (fun _ => rfl)
      (by
        dsimp only [decodeBaseWord, VM.stepSafeAux]
        simp only [u64_and_allOnes_eq]
        rfl)

/-- Continuation reasoning principle for `withBaseStep`: to prove `Q (withBaseStep ... cont)`,
it suffices to prove `Q (cont ...)` given the fallthrough-PC proof and `VM.stepSafeAux` equation. -/
public theorem withBaseStep_spec {α : Type} {P : Prog} (k : BaseKind)
    (w : ByteArray) (o : USize) (hf : o.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit)
    (pc : USize) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k w o hf hz))
    (cont : (pc' : USize) → (hi' mem' : ByteArray) →
      (hhi' : hi'.size < USize.size) → (hmem' : mem'.size < USize.size) →
      (k.isFallthrough = true → pc' = pc + 1) →
      VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k w o hf hz) hins =
        .next pc' hi' mem' ⟨[], [], 0, 0⟩ → α)
    (Q : α → Prop)
    (hQ : ∀ pc' hi' mem' hhi' hmem' hft haux, Q (cont pc' hi' mem' hhi' hmem' hft haux)) :
    Q (withBaseStep P k w o hf hz pc hi mem hhi hmem hins cont) := by
  unfold withBaseStep
  cases k <;> dsimp only <;> exact hQ _ _ _ _ _ _ _

private theorem stepSafeAux_congr_ins {P : Prog} {pc : USize} {hi mem : ByteArray}
    {ctl : VM.CallStk} (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hp : VM.PoolOk ctl.pool) {ins1 ins2 : Instr} (heq : ins1 = ins2)
    (h1 : VM.InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins1)
    (h2 : VM.InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins2) :
    VM.stepSafeAux P P.fns rfl pc hi mem ctl hmem hhi hp false
      (fun h => Bool.noConfusion h) ins1 h1 =
    VM.stepSafeAux P P.fns rfl pc hi mem ctl hmem hhi hp false
      (fun h => Bool.noConfusion h) ins2 h2 := by
  subst heq; rfl

/-- Lift a single `VM.stepSafeAux` `.next` equation on empty `ctl` to arbitrary `ctl`. -/
public theorem stepSafeAux_congr_ctl {P : Prog} {pc : USize} {hi mem : ByteArray}
    {ctl1 ctl2 : VM.CallStk} (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hp1 : VM.PoolOk ctl1.pool) (hp2 : VM.PoolOk ctl2.pool)
    (k : BaseKind) (w : ByteArray) (o : USize) (hf : o.toNat + 8 ≤ w.size)
    (hz : w.size < superWordsLimit)
    (h1 : VM.InstrSafe P ⟨pc, hi, mem, ctl1.stk, ctl1.retCount⟩ (decodeBaseWord k w o hf hz))
    (h2 : VM.InstrSafe P ⟨pc, hi, mem, ctl2.stk, ctl2.retCount⟩ (decodeBaseWord k w o hf hz))
    {pc' : USize} {hi' mem' : ByteArray}
    (hs : VM.stepSafeAux P P.fns rfl pc hi mem ctl1 hmem hhi hp1 false
      (fun h => Bool.noConfusion h) (decodeBaseWord k w o hf hz) h1 =
      .next pc' hi' mem' ctl1) :
    VM.stepSafeAux P P.fns rfl pc hi mem ctl2 hmem hhi hp2 false
      (fun h => Bool.noConfusion h) (decodeBaseWord k w o hf hz) h2 =
      .next pc' hi' mem' ctl2 := by
  cases k <;> dsimp only [decodeBaseWord, VM.stepSafeAux] at hs ⊢ <;>
    first
    | exact hs
    | (cases hs; rfl)
    | (rw [← hs]; simp_all; rfl)

/-- Every `BaseKind` instruction preserves both register frame size `hi.size` and linear memory
size `mem.size` when `VM.stepSafeAux` produces `.next`. -/
public theorem stepSafeAux_base_sizes {P : Prog} {k : BaseKind}
    {w : ByteArray} {o : USize} {hf : o.toNat + 8 ≤ w.size} {hz : w.size < superWordsLimit}
    {pc pc' : USize} {hi hi' mem mem' : ByteArray} {ctl ctl' : VM.CallStk}
    {hmem : mem.size < USize.size} {hhi : hi.size < USize.size} {hp : VM.PoolOk ctl.pool}
    {hins : VM.InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ (decodeBaseWord k w o hf hz)}
    (hstep : VM.stepSafeAux P P.fns rfl pc hi mem ctl hmem hhi hp false
      (fun h => Bool.noConfusion h) (decodeBaseWord k w o hf hz) hins =
      .next pc' hi' mem' ctl') :
    hi'.size = hi.size ∧ mem'.size = mem.size := by
  cases k <;>
    (dsimp only [decodeBaseWord] at hins hstep;
     dsimp only [VM.InstrSafe] at hins;
     dsimp only [VM.stepSafeAux] at hstep;
     try rw [dite_eq_right (fun h => Bool.noConfusion h)] at hstep) <;>
    cases hstep <;>
    exact ⟨by (try rw [Frame.set_size]); (try rw [Frame.set_size]); try rfl,
      by (try rw [superSt1_size]); (try rw [superSt4_size]); (try rw [superSt8_size]); try rfl⟩

/-- Lift a `VM.stepSafeAux` `.next` equation on `(pc, hi, mem, [], 0)` to `VM.stepLoop`. -/
public theorem stepLoop_of_baseAux {P : Prog} {c : VM.LoopCfg} (hc : VM.PoolSafe P c)
    {k : BaseKind} {w : ByteArray} {o : USize}
    {hf : o.toNat + 8 ≤ w.size} {hz : w.size < superWordsLimit}
    (hcode : P.code.uget c.pc hc.hpc = decodeBaseWord k w o hf hz)
    {hins : VM.InstrSafe P ⟨c.pc, c.hi, c.mem, [], 0⟩ (decodeBaseWord k w o hf hz)}
    {pc' : USize} {hi' mem' : ByteArray}
    (haux : VM.stepSafeAux P P.fns rfl c.pc c.hi c.mem ⟨[], [], 0, 0⟩ hc.hmem hc.hhi
      superNilPoolOk false (fun h => Bool.noConfusion h) (decodeBaseWord k w o hf hz) hins =
      .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
    VM.stepLoop P c hc = .next pc' hi' mem' c.ctl := by
  have h1 := stepSafeAux_congr_ctl hc.hmem hc.hhi superNilPoolOk hc.hpool k w o hf hz hins
    (hcode ▸ hc.hins) haux
  have h2 := stepSafeAux_congr_ins hc.hmem hc.hhi hc.hpool hcode hc.hins (hcode ▸ hc.hins)
  exact h2.trans h1

/-- Lift a `VM.stepSafeAux` `.next` equation on `(s.pc, s.hi, s.mem, [], 0)` to `VM.stepSafe`. -/
public theorem stepSafe_of_baseAux {P : Prog} {s : VM.State} (hs : VM.SafeStep P s)
    {k : BaseKind} {w : ByteArray} {o : USize}
    {hf : o.toNat + 8 ≤ w.size} {hz : w.size < superWordsLimit}
    (hcode : P.code.uget s.pc hs.hpc = decodeBaseWord k w o hf hz)
    {hins : VM.InstrSafe P ⟨s.pc, s.hi, s.mem, [], 0⟩ (decodeBaseWord k w o hf hz)}
    {pc' : USize} {hi' mem' : ByteArray}
    (haux : VM.stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨[], [], 0, 0⟩ hs.hmem hs.hhi
      superNilPoolOk false (fun h => Bool.noConfusion h) (decodeBaseWord k w o hf hz) hins =
      .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
    VM.stepSafe P s hs = .next ⟨pc', hi', mem', s.stk, s.retCount⟩ := by
  have hins' : VM.InstrSafe P ⟨s.pc, s.hi, s.mem, s.stk, s.retCount⟩
      (decodeBaseWord k w o hf hz) := by
    rw [← hcode]; exact hs.hins
  have hctl := stepSafeAux_congr_ctl (ctl1 := ⟨[], [], 0, 0⟩)
    (ctl2 := ⟨s.stk, [], s.retCount, 0⟩) hs.hmem hs.hhi superNilPoolOk superNilPoolOk
    k w o hf hz hins hins' haux
  have hinsEq := stepSafeAux_congr_ins (ctl := ⟨s.stk, [], s.retCount, 0⟩)
    hs.hmem hs.hhi superNilPoolOk hcode hs.hins hins'
  exact congrArg VM.LoopOut.toStepOut (hinsEq.trans hctl)

/-! ## 4. Zero-STLF Register Forwarding (`BaseWrite`) & Pair/Triple Inline Executors -/

/-- Direct register reader from `hi` (`0` pending writes). -/
@[expose, always_inline] public def fwdGet0 (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (s : Slot) (hs : Frame.SlotOk hi s) : UInt64 :=
  Frame.get hi s hs hhi

public theorem slotOk_of_size_eq {hi hiS : ByteArray} {s : Slot}
    (hsz : hiS.size = hi.size) (h : Frame.SlotOk hiS s) : Frame.SlotOk hi s := by
  unfold Frame.SlotOk at h ⊢; omega

public theorem slotOk_to_size_eq {hi hiS : ByteArray} {s : Slot}
    (hsz : hiS.size = hi.size) (h : Frame.SlotOk hi s) : Frame.SlotOk hiS s := by
  unfold Frame.SlotOk at h ⊢; omega

/-- Deferred register-file write effect of a single `BaseKind` instruction.
Eliminated completely at compile time by `@[always_inline]` specialization when `k : BaseKind`
is statically known, allowing all reads across a pair/triple to forward values branchlessly
before any `Frame.set` store executes (0 Zen 3 STLF stalls). -/
public inductive BaseWrite (hi : ByteArray) where
  | w0 (taken : Bool) (tgtImm : UInt32)
  | w1 (d : Slot) (v : UInt64) (hd : Frame.SlotOk hi d)
  | w2 (d0 d1 : Slot) (v0 v1 : UInt64) (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1)

@[expose, always_inline] public def BaseWrite.taken {hi : ByteArray} : BaseWrite hi → Bool
  | .w0 t _ => t
  | _ => false

@[expose, always_inline] public def BaseWrite.tgtImm {hi : ByteArray} : BaseWrite hi → UInt32
  | .w0 _ imm => imm
  | _ => 0

/-- Commit a deferred `BaseWrite` to `hiS` (`hiS.size = hi.size`). -/
@[expose, always_inline] public def BaseWrite.apply {hi : ByteArray} (hiS : ByteArray)
    (hsz : hiS.size = hi.size) (hhi : hi.size < USize.size) : BaseWrite hi → ByteArray
  | .w0 _ _ => hiS
  | .w1 d v hd => Frame.set hiS d v (slotOk_to_size_eq hsz hd) (hsz ▸ hhi)
  | .w2 d0 d1 v0 v1 hd0 hd1 =>
    let hi1 := Frame.set hiS d0 v0 (slotOk_to_size_eq hsz hd0) (hsz ▸ hhi)
    have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hsz
    Frame.set hi1 d1 v1 (slotOk_to_size_eq hsz1 hd1) (hsz1 ▸ hhi)

public theorem BaseWrite.apply_size {hi : ByteArray} (hiS : ByteArray)
    (hsz : hiS.size = hi.size) (hhi : hi.size < USize.size) (bw : BaseWrite hi) :
    (bw.apply hiS hsz hhi).size = hi.size := by
  cases bw with
  | w0 _ _ => exact hsz
  | w1 d v hd =>
    dsimp only [BaseWrite.apply]
    rw [Frame.set_size]; exact hsz
  | w2 d0 d1 v0 v1 hd0 hd1 =>
    dsimp only [BaseWrite.apply]
    rw [Frame.set_size, Frame.set_size]; exact hsz

/-- Branchless register-value forwarder layering a deferred `BaseWrite` on top of reader `rd`.
Reads `rd s hs` before any `Frame.set` executes, then selects `v` via `if s == d` (`cmove`). -/
@[expose, always_inline] public def BaseWrite.get {hi : ByteArray} (bw : BaseWrite hi)
    (rd : (s : Slot) → Frame.SlotOk hi s → UInt64)
    (s : Slot) (hs : Frame.SlotOk hi s) : UInt64 :=
  match bw with
  | .w0 _ _ => rd s hs
  | .w1 d1 v1 _ =>
    let raw := rd s hs
    if s == d1 then v1 else raw
  | .w2 d0 d1 v0 v1 _ _ =>
    let raw := rd s hs
    let r0 := if s == d0 then v0 else raw
    if s == d1 then v1 else r0

public theorem BaseWrite.get_eq {hi hiS : ByteArray} (hsz : hiS.size = hi.size)
    (hhi : hi.size < USize.size) (bw : BaseWrite hi)
    (rd : (s : Slot) → Frame.SlotOk hi s → UInt64)
    (hrd : ∀ (s : Slot) (hs : Frame.SlotOk hi s),
      rd s hs = Frame.get hiS s (slotOk_to_size_eq hsz hs) (hsz ▸ hhi))
    (s : Slot) (hs : Frame.SlotOk hi s) :
    bw.get rd s hs =
      Frame.get (bw.apply hiS hsz hhi) s
        (slotOk_to_size_eq (bw.apply_size hiS hsz hhi) hs)
        (bw.apply_size hiS hsz hhi ▸ hhi) := by
  cases bw with
  | w0 _ _ => exact hrd s hs
  | w1 d1 v1 hd1 =>
    dsimp only [BaseWrite.get, BaseWrite.apply]
    by_cases heq : s = d1
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      exact (Frame.get_set_same hiS s v1 (slotOk_to_size_eq hsz hd1) (hsz ▸ hhi)).symm
    · have hbeq : (s == d1) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact (hrd s hs).trans
        (Frame.get_set_other hiS d1 s v1 (Ne.symm heq) (slotOk_to_size_eq hsz hd1)
          (slotOk_to_size_eq hsz hs) (hsz ▸ hhi)).symm
  | w2 d0 d1 v0 v1 hd0 hd1 =>
    dsimp only [BaseWrite.get, BaseWrite.apply]
    let hi1 := Frame.set hiS d0 v0 (slotOk_to_size_eq hsz hd0) (hsz ▸ hhi)
    have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hsz
    have hstep0 : (if (s == d0) = true then v0 else rd s hs) =
        Frame.get hi1 s (slotOk_to_size_eq hsz1 hs) (hsz1 ▸ hhi) := by
      by_cases heq0 : s = d0
      · subst heq0
        simp only [beq_self_eq_true, ↓reduceIte]
        exact (Frame.get_set_same hiS s v0 (slotOk_to_size_eq hsz hd0) (hsz ▸ hhi)).symm
      · have hbeq0 : (s == d0) = false := beq_false_of_ne heq0
        simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
        exact (hrd s hs).trans
          (Frame.get_set_other hiS d0 s v0 (Ne.symm heq0) (slotOk_to_size_eq hsz hd0)
            (slotOk_to_size_eq hsz hs) (hsz ▸ hhi)).symm
    by_cases heq1 : s = d1
    · subst heq1
      simp only [beq_self_eq_true, ↓reduceIte]
      exact (Frame.get_set_same hi1 s v1 (slotOk_to_size_eq hsz1 hd1) (hsz1 ▸ hhi)).symm
    · have hbeq1 : (s == d1) = false := beq_false_of_ne heq1
      simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
      exact hstep0.trans
        (Frame.get_set_other hi1 d1 s v1 (Ne.symm heq1) (slotOk_to_size_eq hsz1 hd1)
          (slotOk_to_size_eq hsz1 hs) (hsz1 ▸ hhi)).symm

/-- Prop-erased oracle contract connecting a register reader `rd` over base `hi` to any
ghost frame `hiS` satisfying `P_hi hiS`. Since `P_hi : ByteArray → Prop` lives purely in `Prop`,
intermediate `Frame.set` terms are completely erased before LCNF and never execute before reads. -/
@[expose] public def BaseReadOk (P : Prog) (k : BaseKind) (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit)
    (pc : USize) (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (rd : (s : Slot) → Frame.SlotOk hi s → UInt64) (P_hi : ByteArray → Prop) : Prop :=
  ∀ hiS, P_hi hiS →
    hiS.size = hi.size ∧
    (∀ (s : Slot) (hs : Frame.SlotOk hi s) (hszS : hiS.size = hi.size),
      rd s hs = Frame.get hiS s (slotOk_to_size_eq hszS hs) (hszS ▸ hhi)) ∧
    VM.InstrSafe P ⟨pc, hiS, mem, [], 0⟩ (decodeBaseWord k w o hf hz)

public theorem baseEval_cmpI_step (P : Prog) (k : BaseKind) (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) (pc : USize)
    (hiS mem : ByteArray) (hmem : mem.size < USize.size) (hhiS : hiS.size < USize.size)
    (oc : CmpCode) (d a : Slot) (imm : UInt64) (sh : UInt8)
    (hk : decodeBaseWord k w o hf hz = .cmpI oc d a imm sh)
    (h : VM.InstrSafe P ⟨pc, hiS, mem, [], 0⟩ (decodeBaseWord k w o hf hz))
    (h' : VM.InstrSafe P ⟨pc, hiS, mem, [], 0⟩ (.cmpI oc d a imm sh))
    (v : UInt64)
    (hv : VM.vmEvalCmp oc sh (Frame.get hiS a h'.2 hhiS) imm = v) :
    VM.stepSafeAux P P.fns rfl pc hiS mem ⟨[], [], 0, 0⟩ hmem hhiS superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord k w o hf hz) h =
      .next (pc + 1) (Frame.set hiS d v h'.1 hhiS) mem ⟨[], [], 0, 0⟩ :=
  superBaseWord_cmpI_step P k w o hf hz pc hiS mem hmem hhiS oc d a imm sh hk h h' v hv

/-- Single-continuation deferred-write `@[always_inline]` CPS evaluator for all 28 `BaseKind`s.
Reads inputs through `rd` without mutating `hi`, passing a `BaseWrite hi` to `cont`. -/
@[expose, always_inline] public def withBaseEval {α : Type} (P : Prog) (k : BaseKind)
    (w : @& ByteArray) (o : USize) (hf : o.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit)
    (pc : USize) (hi : @& ByteArray) (mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (rd : (s : Slot) → Frame.SlotOk hi s → UInt64)
    (P_hi : ByteArray → Prop) (hPhiEx : ∃ hiS, P_hi hiS)
    (hPhi : BaseReadOk P k w o hf hz pc hi mem hhi rd P_hi)
    (cont : (bw : BaseWrite hi) → (mem' : ByteArray) → (hmem' : mem'.size < USize.size) →
      (k.isFallthrough = true → bw.taken = false) →
      (bw.taken = true → bw.tgtImm = simm w o hf hz) →
      (∀ hiS (hp : P_hi hiS),
        VM.stepSafeAux P P.fns rfl pc hiS mem ⟨[], [], 0, 0⟩ hmem ((hPhi hiS hp).1 ▸ hhi)
          superNilPoolOk false (fun hm => Bool.noConfusion hm)
          (decodeBaseWord k w o hf hz) (hPhi hiS hp).2.2 =
          .next (if bw.taken then (bw.tgtImm >>> 3).toUSize else pc + 1)
            (bw.apply hiS (hPhi hiS hp).1 hhi) mem' ⟨[], [], 0, 0⟩) → α) : α :=
  let s1 := ss1 w o hf hz
  let s2 := ss2 w o hf hz
  let s3 := ss3 w o hf hz
  let imm32 := simm w o hf hz
  match k, hPhi with
  | .jmp, hPhi =>
    cont (.w0 true imm32) mem hmem (fun hft => by cases hft) (fun _ => rfl) fun _ _ => rfl
  | .addM64, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.1
    have hs3 : Frame.SlotOk hi s3 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.2
    let v := rd s2 hs2 + rd s3 hs3
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, _⟩ := hPhi hiS hp
      dsimp only [v, BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
      rw [hrdS s2 hs2 hszS, hrdS s3 hs3 hszS, u64_and_allOnes_eq]; rfl
  | .addI64, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2
    let v := rd s2 hs2 + imm32.toUInt64
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, _⟩ := hPhi hiS hp
      dsimp only [v, BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
      rw [hrdS s2 hs2 hszS, u64_and_allOnes_eq]; rfl
  | .jult, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2
    let c : Bool := decide (rd s1 hs1 < rd s2 hs2)
    cont (.w0 c imm32) mem hmem (fun hft => by cases hft) (fun _ => rfl) fun hiS hp => by
      have ⟨hszS, hrdS, _⟩ := hPhi hiS hp
      dsimp only [c, BaseWrite.taken, BaseWrite.tgtImm, BaseWrite.apply, decodeBaseWord,
        VM.stepSafeAux]
      simp only [hrdS s1 hs1 hszS, hrdS s2 hs2 hszS, decide_eq_true_eq]; rfl
  | .shlI64, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2
    let v := rd s2 hs2 <<< (sb3 w o hf hz).toUInt64
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, _⟩ := hPhi hiS hp
      dsimp only [v, BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
      rw [hrdS s2 hs2 hszS, u64_and_allOnes_eq]; rfl
  | .ld4x, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.1
    have hs3 : Frame.SlotOk hi s3 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.2.1
    let addr := rd s2 hs2 + (rd s3 hs3 <<< 2) + imm32.toUInt64
    have haddr : addr.toUSize.toNat + 3 < mem.size := by
      obtain ⟨hiS, hp⟩ := hPhiEx; have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      dsimp only [addr]; rw [hrdS s2 hs2 hszS, hrdS s3 hs3 hszS]
      exact hinsS.2.2.2 (hszS ▸ hhi) _ _
    let v := ld4 mem addr.toUSize haddr hmem
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      have haEq : addr =
          Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi) +
            (Frame.get hiS s3 hinsS.2.2.1 (hszS ▸ hhi) <<< 2) + imm32.toUInt64 := by
        dsimp only [addr]; rw [hrdS s2 hs2 hszS, hrdS s3 hs3 hszS]
      have hvEq : v = ld4 mem
          (Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi) +
            (Frame.get hiS s3 hinsS.2.2.1 (hszS ▸ hhi) <<< 2) + imm32.toUInt64).toUSize
          (hinsS.2.2.2 (hszS ▸ hhi) hinsS.2.1 hinsS.2.2.1) hmem := by
        dsimp only [v]; revert haddr; rw [haEq]; intro _; rfl
      dsimp only [BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
      rw [← hvEq, superLd4_and_ffffffff]; rfl
  | .movI32, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2
    cont (.w1 s1 imm32.toUInt64 hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun _ _ => rfl
  | .ld4, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.1
    let addr := rd s2 hs2
    have haddr : addr.toUSize.toNat + 3 < mem.size := by
      obtain ⟨hiS, hp⟩ := hPhiEx; have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      dsimp only [addr]; rw [hrdS s2 hs2 hszS]; exact hinsS.2.2 (hszS ▸ hhi) _
    let v := ld4 mem addr.toUSize haddr hmem
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      have haEq : addr = Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi) := hrdS s2 hs2 hszS
      have hvEq : v = ld4 mem (Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi)).toUSize
          (hinsS.2.2 (hszS ▸ hhi) hinsS.2.1) hmem := by
        dsimp only [v]; revert haddr; rw [haEq]; intro _; rfl
      dsimp only [BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
      rw [← hvEq, superLd4_and_ffffffff]; rfl
  | .ld8, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.1
    let addr := rd s2 hs2
    have haddr : addr.toUSize.toNat + 7 < mem.size := by
      obtain ⟨hiS, hp⟩ := hPhiEx; have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      dsimp only [addr]; rw [hrdS s2 hs2 hszS]; exact hinsS.2.2 (hszS ▸ hhi) _
    let v := ld8 mem addr.toUSize haddr hmem
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      have haEq : addr = Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi) := hrdS s2 hs2 hszS
      have hvEq : v = ld8 mem (Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi)).toUSize
          (hinsS.2.2 (hszS ▸ hhi) hinsS.2.1) hmem := by
        dsimp only [v]; revert haddr; rw [haEq]; intro _; rfl
      dsimp only [BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
      rw [← hvEq, u64_and_allOnes_eq]; rfl
  | .jnz, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2
    let c := rd s1 hs1 != 0
    cont (.w0 c imm32) mem hmem (fun hft => by cases hft) (fun _ => rfl) fun hiS hp => by
      have ⟨hszS, hrdS, _⟩ := hPhi hiS hp
      dsimp only [c, BaseWrite.taken, BaseWrite.tgtImm, BaseWrite.apply, decodeBaseWord,
        VM.stepSafeAux]
      simp only [hrdS s1 hs1 hszS]; rfl
  | .st4, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.1
    let vv := rd s1 hs1
    let addr := rd s2 hs2
    have haddr : addr.toUSize.toNat + 3 < mem.size := by
      obtain ⟨hiS, hp⟩ := hPhiEx; have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      dsimp only [addr]; rw [hrdS s2 hs2 hszS]; exact hinsS.2.2 (hszS ▸ hhi) _
    let mem' := st4 mem addr.toUSize vv haddr hmem
    cont (.w0 false 0) mem' (superSt4_size mem addr.toUSize vv haddr hmem ▸ hmem)
      (fun _ => rfl) (fun hf0 => by cases hf0) fun hiS hp => by
        have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
        have haEq : addr = Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi) := hrdS s2 hs2 hszS
        have hvEq : vv = Frame.get hiS s1 hinsS.1 (hszS ▸ hhi) := hrdS s1 hs1 hszS
        have hmEq : mem' = st4 mem (Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi)).toUSize
            (Frame.get hiS s1 hinsS.1 (hszS ▸ hhi)) (hinsS.2.2 (hszS ▸ hhi) hinsS.2.1) hmem := by
          dsimp only [mem']; revert haddr; rw [haEq, hvEq]; intro _; rfl
        dsimp only [BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
        simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, hmEq]; rfl
  | .jeqI8, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2
    let c := rd s1 hs1 == (sb2 w o hf hz).toUInt64
    cont (.w0 c imm32) mem hmem (fun hft => by cases hft) (fun _ => rfl) fun hiS hp => by
      have ⟨hszS, hrdS, _⟩ := hPhi hiS hp
      dsimp only [c, BaseWrite.taken, BaseWrite.tgtImm, BaseWrite.apply, decodeBaseWord,
        VM.stepSafeAux]
      simp only [hrdS s1 hs1 hszS]; rfl
  | .lshrI, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2
    let v := rd s2 hs2 >>> (sb3 w o hf hz).toUInt64
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, _⟩ := hPhi hiS hp
      dsimp only [v, BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
      rw [hrdS s2 hs2 hszS]; rfl
  | .jneI8, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2
    let c := rd s1 hs1 != (sb2 w o hf hz).toUInt64
    cont (.w0 c imm32) mem hmem (fun hft => by cases hft) (fun _ => rfl) fun hiS hp => by
      have ⟨hszS, hrdS, _⟩ := hPhi hiS hp
      dsimp only [c, BaseWrite.taken, BaseWrite.tgtImm, BaseWrite.apply, decodeBaseWord,
        VM.stepSafeAux]
      simp only [hrdS s1 hs1 hszS]; rfl
  | .addI32, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2
    let v := (rd s2 hs2 + imm32.toUInt64) &&& 0xffffffff
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, _⟩ := hPhi hiS hp
      dsimp only [v, BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
      rw [hrdS s2 hs2 hszS]; rfl
  | .mov, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2
    let v := rd s2 hs2
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, _⟩ := hPhi hiS hp
      dsimp only [v, BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
      rw [hrdS s2 hs2 hszS]; rfl
  | .juge, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2
    let c : Bool := decide (rd s2 hs2 ≤ rd s1 hs1)
    cont (.w0 c imm32) mem hmem (fun hft => by cases hft) (fun _ => rfl) fun hiS hp => by
      have ⟨hszS, hrdS, _⟩ := hPhi hiS hp
      dsimp only [c, BaseWrite.taken, BaseWrite.tgtImm, BaseWrite.apply, decodeBaseWord,
        VM.stepSafeAux]
      simp only [hrdS s1 hs1 hszS, hrdS s2 hs2 hszS, decide_eq_true_eq]; rfl
  | .st8, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.1
    let vv := rd s1 hs1
    let addr := rd s2 hs2
    have haddr : addr.toUSize.toNat + 7 < mem.size := by
      obtain ⟨hiS, hp⟩ := hPhiEx; have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      dsimp only [addr]; rw [hrdS s2 hs2 hszS]; exact hinsS.2.2 (hszS ▸ hhi) _
    let mem' := st8 mem addr.toUSize vv haddr hmem
    cont (.w0 false 0) mem' (superSt8_size mem addr.toUSize vv haddr hmem ▸ hmem)
      (fun _ => rfl) (fun hf0 => by cases hf0) fun hiS hp => by
        have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
        have haEq : addr = Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi) := hrdS s2 hs2 hszS
        have hvEq : vv = Frame.get hiS s1 hinsS.1 (hszS ▸ hhi) := hrdS s1 hs1 hszS
        have hmEq : mem' = st8 mem (Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi)).toUSize
            (Frame.get hiS s1 hinsS.1 (hszS ▸ hhi)) (hinsS.2.2 (hszS ▸ hhi) hinsS.2.1) hmem := by
          dsimp only [mem']; revert haddr; rw [haEq, hvEq]; intro _; rfl
        dsimp only [BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
        simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, hmEq]; rfl
  | .st1, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.1
    let vv := rd s1 hs1
    let addr := rd s2 hs2
    have haddr : addr.toUSize.toNat < mem.size := by
      obtain ⟨hiS, hp⟩ := hPhiEx; have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      dsimp only [addr]; rw [hrdS s2 hs2 hszS]; exact hinsS.2.2 (hszS ▸ hhi) _
    let mem' := st1 mem addr.toUSize vv haddr
    cont (.w0 false 0) mem' (superSt1_size mem addr.toUSize vv haddr ▸ hmem)
      (fun _ => rfl) (fun hf0 => by cases hf0) fun hiS hp => by
        have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
        have haEq : addr = Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi) := hrdS s2 hs2 hszS
        have hvEq : vv = Frame.get hiS s1 hinsS.1 (hszS ▸ hhi) := hrdS s1 hs1 hszS
        have hmEq : mem' = st1 mem (Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi)).toUSize
            (Frame.get hiS s1 hinsS.1 (hszS ▸ hhi)) (hinsS.2.2 (hszS ▸ hhi) hinsS.2.1) := by
          dsimp only [mem']; revert haddr; rw [haEq, hvEq]; intro _; rfl
        dsimp only [BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
        simp only [Bool.false_eq_true, ↓reduceIte, hmEq]; rfl
  | .andI32, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2
    let v := rd s2 hs2 &&& imm32.toUInt64
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, _⟩ := hPhi hiS hp
      dsimp only [v, BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
      rw [hrdS s2 hs2 hszS]; rfl
  | .ld1x, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.1
    have hs3 : Frame.SlotOk hi s3 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.2.1
    let addr := rd s2 hs2 + rd s3 hs3 + imm32.toUInt64
    have haddr : addr.toUSize.toNat < mem.size := by
      obtain ⟨hiS, hp⟩ := hPhiEx; have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      dsimp only [addr]; rw [hrdS s2 hs2 hszS, hrdS s3 hs3 hszS]
      exact hinsS.2.2.2 (hszS ▸ hhi) _ _
    let v := ld1 mem addr.toUSize haddr
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      have haEq : addr =
          Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi) +
            Frame.get hiS s3 hinsS.2.2.1 (hszS ▸ hhi) + imm32.toUInt64 := by
        dsimp only [addr]; rw [hrdS s2 hs2 hszS, hrdS s3 hs3 hszS]
      have hvEq : v = ld1 mem
          (Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi) +
            Frame.get hiS s3 hinsS.2.2.1 (hszS ▸ hhi) + imm32.toUInt64).toUSize
          (hinsS.2.2.2 (hszS ▸ hhi) hinsS.2.1 hinsS.2.2.1) := by
        dsimp only [v]; revert haddr; rw [haEq]; intro _; rfl
      dsimp only [BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
      rw [← hvEq, superLd1_and_ff]; rfl
  | .ld1, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.1
    let addr := rd s2 hs2
    have haddr : addr.toUSize.toNat < mem.size := by
      obtain ⟨hiS, hp⟩ := hPhiEx; have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      dsimp only [addr]; rw [hrdS s2 hs2 hszS]; exact hinsS.2.2 (hszS ▸ hhi) _
    let v := ld1 mem addr.toUSize haddr
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      have haEq : addr = Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi) := hrdS s2 hs2 hszS
      have hvEq : v = ld1 mem (Frame.get hiS s2 hinsS.2.1 (hszS ▸ hhi)).toUSize
          (hinsS.2.2 (hszS ▸ hhi) hinsS.2.1) := by
        dsimp only [v]; revert haddr; rw [haEq]; intro _; rfl
      dsimp only [BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
      rw [← hvEq, superLd1_and_ff]; rfl
  | .cmpIult32, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2
    let v := if rd s2 hs2 < imm32.toUInt64 then 1 else 0
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      exact baseEval_cmpI_step P .cmpIult32 w o hf hz pc hiS mem hmem (hszS ▸ hhi)
        2 s1 s2 imm32.toUInt64 (sb3 w o hf hz) rfl hinsS hinsS v
        (by dsimp only [v]; simp only [hrdS s2 hs2 hszS]; exact superVmEvalCmp_eq_2 _ _ _)
  | .cmpIuge32, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2
    let v := if imm32.toUInt64 ≤ rd s2 hs2 then 1 else 0
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      exact baseEval_cmpI_step P .cmpIuge32 w o hf hz pc hiS mem hmem (hszS ▸ hhi)
        5 s1 s2 imm32.toUInt64 (sb3 w o hf hz) rfl hinsS hinsS v
        (by dsimp only [v]; simp only [hrdS s2 hs2 hszS]; exact superVmEvalCmp_eq_5 _ _ _)
  | .cmpIsge8, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2
    let v := if superSext8Cmp (rd s2 hs2) imm32.toUInt64 then 1 else 0
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, hinsS⟩ := hPhi hiS hp
      exact baseEval_cmpI_step P .cmpIsge8 w o hf hz pc hiS mem hmem (hszS ▸ hhi)
        9 s1 s2 imm32.toUInt64 56 rfl hinsS hinsS v
        (by dsimp only [v]; simp only [hrdS s2 hs2 hszS]; exact superVmEvalCmp_eq_sge8 _ _)
  | .or, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.1
    have hs3 : Frame.SlotOk hi s3 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.2
    let v := rd s2 hs2 ||| rd s3 hs3
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, _⟩ := hPhi hiS hp
      dsimp only [v, BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
      rw [hrdS s2 hs2 hszS, hrdS s3 hs3 hszS]; rfl
  | .shlI32, hPhi =>
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2
    let v := (rd s2 hs2 <<< (sb3 w o hf hz).toUInt64) &&& 0xffffffff
    cont (.w1 s1 v hs1) mem hmem (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
      have ⟨hszS, hrdS, _⟩ := hPhi hiS hp
      dsimp only [v, BaseWrite.taken, BaseWrite.apply, decodeBaseWord, VM.stepSafeAux]
      rw [hrdS s2 hs2 hszS]; rfl
  | .subb, hPhi =>
    let s4 := ss4 w o hf hz
    let s5 := ss5 w o hf hz
    have hs1 : Frame.SlotOk hi s1 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.1
    have hs2 : Frame.SlotOk hi s2 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.1
    have hs3 : Frame.SlotOk hi s3 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.2.1
    have hs4 : Frame.SlotOk hi s4 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.2.2.1
    have hs5 : Frame.SlotOk hi s5 := by
      obtain ⟨hiS, hp⟩ := hPhiEx; exact slotOk_of_size_eq (hPhi hiS hp).1 (hPhi hiS hp).2.2.2.2.2.2
    let va := rd s3 hs3
    let vb := rd s4 hs4
    let cin : UInt64 := (decide (rd s5 hs5 != 0)).toUInt64
    let r1 : UInt64 := (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
    cont (.w2 s1 s2 (va - vb - cin) r1 hs1 hs2) mem hmem
      (fun _ => rfl) (fun h => by cases h) fun hiS hp => by
        have ⟨hszS, hrdS, _⟩ := hPhi hiS hp
        dsimp only [va, vb, cin, r1, BaseWrite.taken, BaseWrite.apply, decodeBaseWord,
          VM.stepSafeAux]
        simp only [hrdS s3 hs3 hszS, hrdS s4 hs4 hszS, hrdS s5 hs5 hszS, u64_and_allOnes_eq]
        rfl

public theorem withBaseEval_spec {α : Type} {P : Prog} (k : BaseKind)
    (w : ByteArray) (o : USize) (hf : o.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit)
    (pc : USize) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (rd : (s : Slot) → Frame.SlotOk hi s → UInt64)
    (P_hi : ByteArray → Prop) (hPhiEx : ∃ hiS, P_hi hiS)
    (hPhi : BaseReadOk P k w o hf hz pc hi mem hhi rd P_hi)
    (cont : (bw : BaseWrite hi) → (mem' : ByteArray) → (hmem' : mem'.size < USize.size) →
      (k.isFallthrough = true → bw.taken = false) →
      (bw.taken = true → bw.tgtImm = simm w o hf hz) →
      (∀ hiS (hp : P_hi hiS),
        VM.stepSafeAux P P.fns rfl pc hiS mem ⟨[], [], 0, 0⟩ hmem ((hPhi hiS hp).1 ▸ hhi)
          superNilPoolOk false (fun hm => Bool.noConfusion hm)
          (decodeBaseWord k w o hf hz) (hPhi hiS hp).2.2 =
          .next (if bw.taken then (bw.tgtImm >>> 3).toUSize else pc + 1)
            (bw.apply hiS (hPhi hiS hp).1 hhi) mem' ⟨[], [], 0, 0⟩) → α)
    (Q : α → Prop)
    (hQ : ∀ bw m' hm' hft htgt haux, Q (cont bw m' hm' hft htgt haux)) :
    Q (withBaseEval P k w o hf hz pc hi mem hhi hmem rd P_hi hPhiEx hPhi cont) := by
  unfold withBaseEval
  cases k <;> dsimp only <;> exact hQ ..

public theorem usize_add_two_add_one (pc : USize) : (pc + 2) + 1 = pc + 3 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have htwo : (2 : USize) + 1 = 3 := by
    apply USize.toNat.inj
    have h1_lt : 1 < 2 ^ System.Platform.numBits := by omega
    have h2_lt : 2 < 2 ^ System.Platform.numBits := by omega
    have h3_lt : 3 < 2 ^ System.Platform.numBits := by omega
    have h1 : (1 : USize).toNat = 1 := by
      change 1 % USize.size = 1; exact Nat.mod_eq_of_lt (by simpa [USize.size] using h1_lt)
    have h2 : (2 : USize).toNat = 2 := by
      change 2 % USize.size = 2; exact Nat.mod_eq_of_lt (by simpa [USize.size] using h2_lt)
    have h3 : (3 : USize).toNat = 3 := by
      change 3 % USize.size = 3; exact Nat.mod_eq_of_lt (by simpa [USize.size] using h3_lt)
    rw [USize.toNat_add, h2, h1, h3]
    change 3 % USize.size = 3; exact Nat.mod_eq_of_lt (by simpa [USize.size] using h3_lt)
  rw [USize.add_assoc, htwo]

public theorem baseReadOk_step {P : Prog} {k : BaseKind} {w : ByteArray} {o : USize}
    {hf : o.toNat + 8 ≤ w.size} {hz : w.size < superWordsLimit} {pc : USize}
    {hi hiS mem : ByteArray} (hsz : hiS.size = hi.size) (hhi : hi.size < USize.size)
    (bw : BaseWrite hi) (rd : (s : Slot) → Frame.SlotOk hi s → UInt64)
    (hrd : ∀ (s : Slot) (hs : Frame.SlotOk hi s),
      rd s hs = Frame.get hiS s (slotOk_to_size_eq hsz hs) (hsz ▸ hhi))
    (hins : VM.InstrSafe P ⟨pc, bw.apply hiS hsz hhi, mem, [], 0⟩ (decodeBaseWord k w o hf hz)) :
    BaseReadOk P k w o hf hz pc hi mem hhi (bw.get rd) (fun h => h = bw.apply hiS hsz hhi) := by
  intro hi' hp; subst hp
  exact ⟨bw.apply_size hiS hsz hhi, fun s hs _ => bw.get_eq hsz hhi rd hrd s hs, hins⟩

/-- Core STLF-free 2-op superinstruction CPS executor with deferred register writes and
branchless forwarding (`BaseWrite.get`). Executes BOTH reads before committing any `Frame.set`. -/
@[expose, always_inline] public def execSuperPairCore {α : Type} (P : Prog)
    (k1 k2 : BaseKind) (hft1 : k1.isFallthrough = true)
    (w : @& ByteArray) (o1 o2 : USize)
    (hf1 : o1.toNat + 8 ≤ w.size) (hf2 : o2.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit)
    (pc : USize) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hins1 : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k1 w o1 hf1 hz))
    (hstep2 : ∀ (hi1 mem1 : ByteArray),
      VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 1, hi1, mem1, [], 0⟩ (decodeBaseWord k2 w o2 hf2 hz))
    (cont : (taken : Bool) → (tgtImm : UInt32) →
      (hft : k2.isFallthrough = true → taken = false) →
      (htgt : taken = true → tgtImm = simm w o2 hf2 hz) →
      (hi1 mem1 : ByteArray) → (hhi1 : hi1.size < USize.size) → (hmem1 : mem1.size < USize.size) →
      (hi2 mem2 : ByteArray) → (hhi2 : hi2.size < USize.size) → (hmem2 : mem2.size < USize.size) →
      (haux1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩) →
      (haux2 : VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ hmem1 hhi1
        superNilPoolOk false (fun h => Bool.noConfusion h) (decodeBaseWord k2 w o2 hf2 hz)
        (hstep2 hi1 mem1 haux1) =
        .next (if taken then (tgtImm >>> 3).toUSize else pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩) →
      α) : α :=
  have hadd2 := usize_add_one_add_one pc
  have hPhi1 : BaseReadOk P k1 w o1 hf1 hz pc hi mem hhi (fwdGet0 hi hhi) (fun h => h = hi) := by
    intro hiS hp; subst hp; exact ⟨rfl, fun _ _ _ => rfl, hins1⟩
  withBaseEval P k1 w o1 hf1 hz pc hi mem hhi hmem (fwdGet0 hi hhi) (fun h => h = hi) ⟨hi, rfl⟩
    hPhi1 fun bw1 mem1 hmem1 hft1' _ haux1 =>
      have ha1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
          (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
          .next (pc + 1) (bw1.apply hi rfl hhi) mem1 ⟨[], [], 0, 0⟩ := by
        have h1 := haux1 hi rfl
        rw [hft1' hft1] at h1
        exact h1
      withBaseEval P k2 w o2 hf2 hz (pc + 1) hi mem1 hhi hmem1 (bw1.get (fwdGet0 hi hhi))
        (fun h => h = bw1.apply hi rfl hhi) ⟨bw1.apply hi rfl hhi, rfl⟩
        (baseReadOk_step rfl hhi bw1 (fwdGet0 hi hhi) (fun _ _ => rfl)
          (hstep2 (bw1.apply hi rfl hhi) mem1 ha1))
        fun bw2 mem2 hmem2 hft2' htgt2 haux2 =>
          let hi1 := bw1.apply hi rfl hhi
          have hsz1 : hi1.size = hi.size := bw1.apply_size hi rfl hhi
          have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
          let hi2 := bw2.apply hi1 hsz1 hhi
          have hhi2 : hi2.size < USize.size := bw2.apply_size hi1 hsz1 hhi ▸ hhi
          cont bw2.taken bw2.tgtImm hft2' htgt2 hi1 mem1 hhi1 hmem1 hi2 mem2 hhi2 hmem2 ha1
            (by
              have h2 := haux2 hi1 rfl
              rw [hadd2] at h2
              exact h2)

public theorem execSuperPairCore_spec {α : Type} {P : Prog}
    (k1 k2 : BaseKind) (hft1 : k1.isFallthrough = true)
    (w : ByteArray) (o1 o2 : USize)
    (hf1 : o1.toNat + 8 ≤ w.size) (hf2 : o2.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit)
    (pc : USize) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hins1 : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k1 w o1 hf1 hz))
    (hstep2 : ∀ (hi1 mem1 : ByteArray),
      VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 1, hi1, mem1, [], 0⟩ (decodeBaseWord k2 w o2 hf2 hz))
    (cont : (taken : Bool) → (tgtImm : UInt32) →
      (hft : k2.isFallthrough = true → taken = false) →
      (htgt : taken = true → tgtImm = simm w o2 hf2 hz) →
      (hi1 mem1 : ByteArray) → (hhi1 : hi1.size < USize.size) → (hmem1 : mem1.size < USize.size) →
      (hi2 mem2 : ByteArray) → (hhi2 : hi2.size < USize.size) → (hmem2 : mem2.size < USize.size) →
      (haux1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩) →
      (haux2 : VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ hmem1 hhi1
        superNilPoolOk false (fun h => Bool.noConfusion h) (decodeBaseWord k2 w o2 hf2 hz)
        (hstep2 hi1 mem1 haux1) =
        .next (if taken then (tgtImm >>> 3).toUSize else pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩) →
      α)
    (Q : α → Prop)
    (hQ : ∀ taken tgtImm hft htgt hi1 mem1 hhi1 hmem1 hi2 mem2 hhi2 hmem2 haux1 haux2,
      Q (cont taken tgtImm hft htgt hi1 mem1 hhi1 hmem1 hi2 mem2 hhi2 hmem2 haux1 haux2)) :
    Q (execSuperPairCore P k1 k2 hft1 w o1 o2 hf1 hf2 hz pc hi mem hhi hmem hins1 hstep2 cont) := by
  unfold execSuperPairCore
  apply withBaseEval_spec
  intro _ _ _ _ _ _
  apply withBaseEval_spec
  intro _ _ _ _ _ _
  exact hQ ..

/-- `@[always_inline]` 2-op superinstruction CPS executor with STLF-free register forwarding. -/
@[expose, always_inline] public def execSuperPair {α : Type} (P : Prog)
    (k1 k2 : BaseKind) (hft1 : k1.isFallthrough = true)
    (w : @& ByteArray) (o1 o2 : USize)
    (hf1 : o1.toNat + 8 ≤ w.size) (hf2 : o2.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit)
    (pc : USize) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hins1 : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k1 w o1 hf1 hz))
    (hstep2 : ∀ (hi1 mem1 : ByteArray),
      VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 1, hi1, mem1, [], 0⟩ (decodeBaseWord k2 w o2 hf2 hz))
    (cont : (pc1 : USize) → (hi1 mem1 : ByteArray) →
      (hhi1 : hi1.size < USize.size) → (hmem1 : mem1.size < USize.size) →
      (pc2 : USize) → (hi2 mem2 : ByteArray) →
      (hhi2 : hi2.size < USize.size) → (hmem2 : mem2.size < USize.size) →
      (h1 : pc1 = pc + 1) →
      (haux1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩) →
      (haux2 : VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ hmem1 hhi1
        superNilPoolOk false (fun h => Bool.noConfusion h) (decodeBaseWord k2 w o2 hf2 hz)
        (hstep2 hi1 mem1 haux1) = .next pc2 hi2 mem2 ⟨[], [], 0, 0⟩) → α) : α :=
  execSuperPairCore P k1 k2 hft1 w o1 o2 hf1 hf2 hz pc hi mem hhi hmem hins1 hstep2
    fun taken tgtImm _ _ hi1 mem1 hhi1 hmem1 hi2 mem2 hhi2 hmem2 haux1 haux2 =>
      cont (pc + 1) hi1 mem1 hhi1 hmem1 (if taken then (tgtImm >>> 3).toUSize else pc + 2)
        hi2 mem2 hhi2 hmem2 rfl haux1 haux2

/-- Generic specification principle for `execSuperPair`. -/
public theorem execSuperPair_spec {α : Type} {P : Prog}
    (k1 k2 : BaseKind) (hft1 : k1.isFallthrough = true)
    (w : ByteArray) (o1 o2 : USize)
    (hf1 : o1.toNat + 8 ≤ w.size) (hf2 : o2.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit)
    (pc : USize) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hins1 : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k1 w o1 hf1 hz))
    (hstep2 : ∀ (hi1 mem1 : ByteArray),
      VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 1, hi1, mem1, [], 0⟩ (decodeBaseWord k2 w o2 hf2 hz))
    (cont : (pc1 : USize) → (hi1 mem1 : ByteArray) →
      (hhi1 : hi1.size < USize.size) → (hmem1 : mem1.size < USize.size) →
      (pc2 : USize) → (hi2 mem2 : ByteArray) →
      (hhi2 : hi2.size < USize.size) → (hmem2 : mem2.size < USize.size) →
      (h1 : pc1 = pc + 1) →
      (haux1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩) →
      (haux2 : VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ hmem1 hhi1
        superNilPoolOk false (fun h => Bool.noConfusion h) (decodeBaseWord k2 w o2 hf2 hz)
        (hstep2 hi1 mem1 haux1) = .next pc2 hi2 mem2 ⟨[], [], 0, 0⟩) → α)
    (Q : α → Prop)
    (hQ : ∀ pc1 hi1 mem1 hhi1 hmem1 pc2 hi2 mem2 hhi2 hmem2 h1 haux1 haux2,
      Q (cont pc1 hi1 mem1 hhi1 hmem1 pc2 hi2 mem2 hhi2 hmem2 h1 haux1 haux2)) :
    Q (execSuperPair P k1 k2 hft1 w o1 o2 hf1 hf2 hz pc hi mem hhi hmem hins1 hstep2 cont) := by
  unfold execSuperPair
  apply execSuperPairCore_spec
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact hQ ..

/-- Core STLF-free 3-op superinstruction CPS executor with deferred register writes and
branchless 2-deep register forwarding (`bw1.get` into step 2, `bw2.get (bw1.get ...)` into step 3).
All 3 steps read from `hi` before ANY `Frame.set` store executes. -/
@[expose, always_inline] public def execSuperTripleCore {α : Type} (P : Prog)
    (k1 k2 k3 : BaseKind) (hft1 : k1.isFallthrough = true) (hft2 : k2.isFallthrough = true)
    (w : @& ByteArray) (o1 o2 o3 : USize)
    (hf1 : o1.toNat + 8 ≤ w.size) (hf2 : o2.toNat + 8 ≤ w.size) (hf3 : o3.toNat + 8 ≤ w.size)
    (hz : w.size < superWordsLimit)
    (pc : USize) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hins1 : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k1 w o1 hf1 hz))
    (hstep2 : ∀ (hi1 mem1 : ByteArray),
      VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 1, hi1, mem1, [], 0⟩ (decodeBaseWord k2 w o2 hf2 hz))
    (hstep3 : ∀ (hi1 mem1 : ByteArray) (hhi1 : hi1.size < USize.size)
      (hmem1 : mem1.size < USize.size)
      (haux1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
      (hi2 mem2 : ByteArray),
      VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ hmem1 hhi1 superNilPoolOk
        false (fun h => Bool.noConfusion h) (decodeBaseWord k2 w o2 hf2 hz)
        (hstep2 hi1 mem1 haux1) = .next (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 2, hi2, mem2, [], 0⟩ (decodeBaseWord k3 w o3 hf3 hz))
    (cont : (taken : Bool) → (tgtImm : UInt32) →
      (hft : k3.isFallthrough = true → taken = false) →
      (htgt : taken = true → tgtImm = simm w o3 hf3 hz) →
      (hi1 mem1 : ByteArray) → (hhi1 : hi1.size < USize.size) → (hmem1 : mem1.size < USize.size) →
      (hi2 mem2 : ByteArray) → (hhi2 : hi2.size < USize.size) → (hmem2 : mem2.size < USize.size) →
      (hi3 mem3 : ByteArray) → (hhi3 : hi3.size < USize.size) → (hmem3 : mem3.size < USize.size) →
      (haux1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩) →
      (haux2 : VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ hmem1 hhi1
        superNilPoolOk false (fun h => Bool.noConfusion h) (decodeBaseWord k2 w o2 hf2 hz)
        (hstep2 hi1 mem1 haux1) = .next (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩) →
      (haux3 : VM.stepSafeAux P P.fns rfl (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩ hmem2 hhi2
        superNilPoolOk false (fun h => Bool.noConfusion h) (decodeBaseWord k3 w o3 hf3 hz)
        (hstep3 hi1 mem1 hhi1 hmem1 haux1 hi2 mem2 haux2) =
        .next (if taken then (tgtImm >>> 3).toUSize else pc + 3) hi3 mem3 ⟨[], [], 0, 0⟩) →
      α) : α :=
  have hadd2 := usize_add_one_add_one pc
  have hadd3 := usize_add_two_add_one pc
  have hPhi1 : BaseReadOk P k1 w o1 hf1 hz pc hi mem hhi (fwdGet0 hi hhi) (fun h => h = hi) := by
    intro hiS hp; subst hp; exact ⟨rfl, fun _ _ _ => rfl, hins1⟩
  withBaseEval P k1 w o1 hf1 hz pc hi mem hhi hmem (fwdGet0 hi hhi) (fun h => h = hi) ⟨hi, rfl⟩
    hPhi1 fun bw1 mem1 hmem1 hft1' _ haux1 =>
      have ha1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
          (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
          .next (pc + 1) (bw1.apply hi rfl hhi) mem1 ⟨[], [], 0, 0⟩ := by
        have h1 := haux1 hi rfl
        rw [hft1' hft1] at h1
        exact h1
      withBaseEval P k2 w o2 hf2 hz (pc + 1) hi mem1 hhi hmem1 (bw1.get (fwdGet0 hi hhi))
        (fun h => h = bw1.apply hi rfl hhi) ⟨bw1.apply hi rfl hhi, rfl⟩
        (baseReadOk_step rfl hhi bw1 (fwdGet0 hi hhi) (fun _ _ => rfl)
          (hstep2 (bw1.apply hi rfl hhi) mem1 ha1))
        fun bw2 mem2 hmem2 hft2' _ haux2 =>
          have hsz1G : (bw1.apply hi rfl hhi).size = hi.size := bw1.apply_size hi rfl hhi
          have hhi1G : (bw1.apply hi rfl hhi).size < USize.size := by rw [hsz1G]; exact hhi
          have ha2 : VM.stepSafeAux P P.fns rfl (pc + 1) (bw1.apply hi rfl hhi) mem1 ⟨[], [], 0, 0⟩
              hmem1 hhi1G superNilPoolOk false (fun h => Bool.noConfusion h)
              (decodeBaseWord k2 w o2 hf2 hz) (hstep2 (bw1.apply hi rfl hhi) mem1 ha1) =
              .next (pc + 2) (bw2.apply (bw1.apply hi rfl hhi) hsz1G hhi) mem2 ⟨[], [], 0, 0⟩ := by
            have h2 := haux2 (bw1.apply hi rfl hhi) rfl
            rw [hft2' hft2, hadd2] at h2
            exact h2
          withBaseEval P k3 w o3 hf3 hz (pc + 2) hi mem2 hhi hmem2
            (bw2.get (bw1.get (fwdGet0 hi hhi)))
            (fun h => h = bw2.apply (bw1.apply hi rfl hhi) hsz1G hhi)
            ⟨bw2.apply (bw1.apply hi rfl hhi) hsz1G hhi, rfl⟩
            (baseReadOk_step hsz1G hhi bw2 (bw1.get (fwdGet0 hi hhi))
              (fun s hs => bw1.get_eq rfl hhi (fwdGet0 hi hhi) (fun _ _ => rfl) s hs)
              (hstep3 (bw1.apply hi rfl hhi) mem1 hhi1G hmem1 ha1
                (bw2.apply (bw1.apply hi rfl hhi) hsz1G hhi) mem2 ha2))
            fun bw3 mem3 hmem3 hft3' htgt3 haux3 =>
              let hi1 := bw1.apply hi rfl hhi
              have hsz1 : hi1.size = hi.size := bw1.apply_size hi rfl hhi
              have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
              let hi2 := bw2.apply hi1 hsz1 hhi
              have hsz2 : hi2.size = hi.size := bw2.apply_size hi1 hsz1 hhi
              have hhi2 : hi2.size < USize.size := hsz2 ▸ hhi
              let hi3 := bw3.apply hi2 hsz2 hhi
              have hhi3 : hi3.size < USize.size := bw3.apply_size hi2 hsz2 hhi ▸ hhi
              cont bw3.taken bw3.tgtImm hft3' htgt3 hi1 mem1 hhi1 hmem1 hi2 mem2 hhi2 hmem2
                hi3 mem3 hhi3 hmem3 ha1 ha2
                (by
                  have h3 := haux3 hi2 rfl
                  rw [hadd3] at h3
                  exact h3)

public theorem execSuperTripleCore_spec {α : Type} {P : Prog}
    (k1 k2 k3 : BaseKind) (hft1 : k1.isFallthrough = true) (hft2 : k2.isFallthrough = true)
    (w : ByteArray) (o1 o2 o3 : USize)
    (hf1 : o1.toNat + 8 ≤ w.size) (hf2 : o2.toNat + 8 ≤ w.size) (hf3 : o3.toNat + 8 ≤ w.size)
    (hz : w.size < superWordsLimit)
    (pc : USize) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hins1 : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k1 w o1 hf1 hz))
    (hstep2 : ∀ (hi1 mem1 : ByteArray),
      VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 1, hi1, mem1, [], 0⟩ (decodeBaseWord k2 w o2 hf2 hz))
    (hstep3 : ∀ (hi1 mem1 : ByteArray) (hhi1 : hi1.size < USize.size)
      (hmem1 : mem1.size < USize.size)
      (haux1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
      (hi2 mem2 : ByteArray),
      VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ hmem1 hhi1 superNilPoolOk
        false (fun h => Bool.noConfusion h) (decodeBaseWord k2 w o2 hf2 hz)
        (hstep2 hi1 mem1 haux1) = .next (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 2, hi2, mem2, [], 0⟩ (decodeBaseWord k3 w o3 hf3 hz))
    (cont : (taken : Bool) → (tgtImm : UInt32) →
      (hft : k3.isFallthrough = true → taken = false) →
      (htgt : taken = true → tgtImm = simm w o3 hf3 hz) →
      (hi1 mem1 : ByteArray) → (hhi1 : hi1.size < USize.size) → (hmem1 : mem1.size < USize.size) →
      (hi2 mem2 : ByteArray) → (hhi2 : hi2.size < USize.size) → (hmem2 : mem2.size < USize.size) →
      (hi3 mem3 : ByteArray) → (hhi3 : hi3.size < USize.size) → (hmem3 : mem3.size < USize.size) →
      (haux1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩) →
      (haux2 : VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ hmem1 hhi1
        superNilPoolOk false (fun h => Bool.noConfusion h) (decodeBaseWord k2 w o2 hf2 hz)
        (hstep2 hi1 mem1 haux1) = .next (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩) →
      (haux3 : VM.stepSafeAux P P.fns rfl (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩ hmem2 hhi2
        superNilPoolOk false (fun h => Bool.noConfusion h) (decodeBaseWord k3 w o3 hf3 hz)
        (hstep3 hi1 mem1 hhi1 hmem1 haux1 hi2 mem2 haux2) =
        .next (if taken then (tgtImm >>> 3).toUSize else pc + 3) hi3 mem3 ⟨[], [], 0, 0⟩) →
      α)
    (Q : α → Prop)
    (hQ : ∀ taken tgtImm hft htgt hi1 mem1 hhi1 hmem1 hi2 mem2 hhi2 hmem2 hi3 mem3 hhi3 hmem3
      haux1 haux2 haux3,
      Q (cont taken tgtImm hft htgt hi1 mem1 hhi1 hmem1 hi2 mem2 hhi2 hmem2 hi3 mem3 hhi3 hmem3
        haux1 haux2 haux3)) :
    Q (execSuperTripleCore P k1 k2 k3 hft1 hft2 w o1 o2 o3 hf1 hf2 hf3 hz pc hi mem hhi hmem
        hins1 hstep2 hstep3 cont) := by
  unfold execSuperTripleCore
  apply withBaseEval_spec
  intro _ _ _ _ _ _
  apply withBaseEval_spec
  intro _ _ _ _ _ _
  apply withBaseEval_spec
  intro _ _ _ _ _ _
  exact hQ ..

/-- `@[always_inline]` 3-op superinstruction CPS executor with STLF-free 2-deep register
forwarding. -/
@[expose, always_inline] public def execSuperTriple {α : Type} (P : Prog)
    (k1 k2 k3 : BaseKind) (hft1 : k1.isFallthrough = true) (hft2 : k2.isFallthrough = true)
    (w : @& ByteArray) (o1 o2 o3 : USize)
    (hf1 : o1.toNat + 8 ≤ w.size) (hf2 : o2.toNat + 8 ≤ w.size) (hf3 : o3.toNat + 8 ≤ w.size)
    (hz : w.size < superWordsLimit)
    (pc : USize) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hins1 : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k1 w o1 hf1 hz))
    (hstep2 : ∀ (hi1 mem1 : ByteArray),
      VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 1, hi1, mem1, [], 0⟩ (decodeBaseWord k2 w o2 hf2 hz))
    (hstep3 : ∀ (hi1 mem1 : ByteArray) (hhi1 : hi1.size < USize.size)
      (hmem1 : mem1.size < USize.size)
      (haux1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
      (hi2 mem2 : ByteArray),
      VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ hmem1 hhi1 superNilPoolOk
        false (fun h => Bool.noConfusion h) (decodeBaseWord k2 w o2 hf2 hz)
        (hstep2 hi1 mem1 haux1) = .next (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 2, hi2, mem2, [], 0⟩ (decodeBaseWord k3 w o3 hf3 hz))
    (cont : (pc1 : USize) → (hi1 mem1 : ByteArray) →
      (hhi1 : hi1.size < USize.size) → (hmem1 : mem1.size < USize.size) →
      (pc2 : USize) → (hi2 mem2 : ByteArray) →
      (hhi2 : hi2.size < USize.size) → (hmem2 : mem2.size < USize.size) →
      (pc3 : USize) → (hi3 mem3 : ByteArray) →
      (hhi3 : hi3.size < USize.size) → (hmem3 : mem3.size < USize.size) →
      (h1 : pc1 = pc + 1) → (h2 : pc2 = pc + 2) →
      (haux1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩) →
      (haux2 : VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ hmem1 hhi1
        superNilPoolOk false (fun h => Bool.noConfusion h) (decodeBaseWord k2 w o2 hf2 hz)
        (hstep2 hi1 mem1 haux1) = .next (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩) →
      (haux3 : VM.stepSafeAux P P.fns rfl (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩ hmem2 hhi2
        superNilPoolOk false (fun h => Bool.noConfusion h) (decodeBaseWord k3 w o3 hf3 hz)
        (hstep3 hi1 mem1 hhi1 hmem1 haux1 hi2 mem2 haux2) =
        .next pc3 hi3 mem3 ⟨[], [], 0, 0⟩) → α) : α :=
  execSuperTripleCore P k1 k2 k3 hft1 hft2 w o1 o2 o3 hf1 hf2 hf3 hz pc hi mem hhi hmem
    hins1 hstep2 hstep3
    fun taken tgtImm _ _ hi1 mem1 hhi1 hmem1 hi2 mem2 hhi2 hmem2 hi3 mem3 hhi3 hmem3
        haux1 haux2 haux3 =>
      cont (pc + 1) hi1 mem1 hhi1 hmem1 (pc + 2) hi2 mem2 hhi2 hmem2
        (if taken then (tgtImm >>> 3).toUSize else pc + 3) hi3 mem3 hhi3 hmem3
        rfl rfl haux1 haux2 haux3

/-- Generic specification principle for `execSuperTriple`. -/
public theorem execSuperTriple_spec {α : Type} {P : Prog}
    (k1 k2 k3 : BaseKind) (hft1 : k1.isFallthrough = true) (hft2 : k2.isFallthrough = true)
    (w : ByteArray) (o1 o2 o3 : USize)
    (hf1 : o1.toNat + 8 ≤ w.size) (hf2 : o2.toNat + 8 ≤ w.size) (hf3 : o3.toNat + 8 ≤ w.size)
    (hz : w.size < superWordsLimit)
    (pc : USize) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hins1 : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k1 w o1 hf1 hz))
    (hstep2 : ∀ (hi1 mem1 : ByteArray),
      VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 1, hi1, mem1, [], 0⟩ (decodeBaseWord k2 w o2 hf2 hz))
    (hstep3 : ∀ (hi1 mem1 : ByteArray) (hhi1 : hi1.size < USize.size)
      (hmem1 : mem1.size < USize.size)
      (haux1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
      (hi2 mem2 : ByteArray),
      VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ hmem1 hhi1 superNilPoolOk
        false (fun h => Bool.noConfusion h) (decodeBaseWord k2 w o2 hf2 hz)
        (hstep2 hi1 mem1 haux1) = .next (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 2, hi2, mem2, [], 0⟩ (decodeBaseWord k3 w o3 hf3 hz))
    (cont : (pc1 : USize) → (hi1 mem1 : ByteArray) →
      (hhi1 : hi1.size < USize.size) → (hmem1 : mem1.size < USize.size) →
      (pc2 : USize) → (hi2 mem2 : ByteArray) →
      (hhi2 : hi2.size < USize.size) → (hmem2 : mem2.size < USize.size) →
      (pc3 : USize) → (hi3 mem3 : ByteArray) →
      (hhi3 : hi3.size < USize.size) → (hmem3 : mem3.size < USize.size) →
      (h1 : pc1 = pc + 1) → (h2 : pc2 = pc + 2) →
      (haux1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w o1 hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩) →
      (haux2 : VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ hmem1 hhi1
        superNilPoolOk false (fun h => Bool.noConfusion h) (decodeBaseWord k2 w o2 hf2 hz)
        (hstep2 hi1 mem1 haux1) = .next (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩) →
      (haux3 : VM.stepSafeAux P P.fns rfl (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩ hmem2 hhi2
        superNilPoolOk false (fun h => Bool.noConfusion h) (decodeBaseWord k3 w o3 hf3 hz)
        (hstep3 hi1 mem1 hhi1 hmem1 haux1 hi2 mem2 haux2) =
        .next pc3 hi3 mem3 ⟨[], [], 0, 0⟩) → α)
    (Q : α → Prop)
    (hQ : ∀ pc1 hi1 mem1 hhi1 hmem1 pc2 hi2 mem2 hhi2 hmem2 pc3 hi3 mem3 hhi3 hmem3
      h1 h2 haux1 haux2 haux3,
      Q (cont pc1 hi1 mem1 hhi1 hmem1 pc2 hi2 mem2 hhi2 hmem2 pc3 hi3 mem3 hhi3 hmem3
        h1 h2 haux1 haux2 haux3)) :
    Q (execSuperTriple P k1 k2 k3 hft1 hft2 w o1 o2 o3 hf1 hf2 hf3 hz pc hi mem hhi hmem
        hins1 hstep2 hstep3 cont) := by
  unfold execSuperTriple
  apply execSuperTripleCore_spec
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact hQ ..

end LeanQbe.T.FastInterp
