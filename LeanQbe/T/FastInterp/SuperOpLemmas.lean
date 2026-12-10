/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.SuperOpSpec
public import LeanQbe.T.FastInterp.VMStep
public import LeanQbe.T.FastInterp.VMSuperLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas

/-!
# CFG-Safe Superinstruction Soundness & Generic Composition Lemmas (`SuperOpLemmas`)

Establishes (`<= std3`, zero `sorry`/`unsafe`/`maxHeartbeats`/`native_decide`/`bv_decide`):
1. `computeSuperTargets_complete`, `verifySuperScan_sound`, and `verifySuperWords_sound`:
   decidable validation guarantees no superinstruction ever spans across PC `0`, a function
   entry/end, a jump/branch target, or a `.call` return site.
2. Generic `Acc (Relation.TransGen R)`, 2-step & 3-step `VM.SafeHalts`
   composition soundness theorems (`safeHalts_step2`, `safeHalts_step3`).
3. Minimal `BaseKind` safety/mask/PC helper lemmas shared by `Pack64SuperChain*` and `Pack64VMStep`.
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
              k1.canFallthrough = true ∧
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
              k1.canFallthrough = true ∧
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
        | .pair k1 k2 =>
          ∃ (h1 : pc + 1 < P.code.size),
            tgts[pc + 1]'(ht ▸ h1) = false ∧
            (k1.isFallthrough = false → (words[pc * 8 + 4]'(by omega) &&& 7) = 0) ∧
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
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
            refine ⟨h1, hok.1.1.1, fun hft => ?_, hok.1.2, hok.2⟩
            rcases hok.1.1.2 with ht | hal
            · rw [hft] at ht; cases ht
            · exact hal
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
            k1.canFallthrough = true ∧
            (k1.isFallthrough = false →
              (words[pc * 8 + 4]'(by have := verifySuperWords_size h; omega) &&& 7) = 0) ∧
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
      | .pair k1 _ => k1.canFallthrough = true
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
    obtain ⟨h1, ht1, hal1, hw1, _⟩ := hm
    refine ⟨h1, fun hit => ?_, hwf, hal1, hw1⟩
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
    obtain ⟨h1, _, _, _, hch⟩ := hm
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

/-! ## 3. Shared `BaseKind` Safety, Mask, & PC Helpers -/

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

private theorem u32_or_bytes_and7 (a b c d : UInt8) :
    ((a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)) &&& 7) =
      (a &&& 7).toUInt32 := by
  apply UInt32.toNat.inj
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_shiftLeft,
    UInt8.toNat_toUInt32, UInt8.toNat_and, Nat.testBit_and, Nat.testBit_or,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  have h7 : (7 : UInt32).toNat = 7 := rfl
  have h78 : (7 : UInt8).toNat = 7 := rfl
  have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
  have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
  have h24 : (24 : UInt32).toNat % 32 = 24 := rfl
  rw [h7, h78, h8, h16, h24]
  by_cases hi : i < 3
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  · have h7f : Nat.testBit 7 i = false := by
      unfold Nat.testBit
      have hlt : 7 < 2 ^ i :=
        Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
      rfl
    simp [h7f]

/-- If the low byte of little-endian `simm` at `off + 4` has its bottom 3 bits clear, then
`(simm w off hf hz &&& 7) = 0`. -/
public theorem u32_and7_of_lsb_byte {w : ByteArray} {off : USize}
    {hf : off.toNat + 8 ≤ w.size} {hz : w.size < superWordsLimit}
    (h : (w[off.toNat + 4]'(by omega) &&& 7) = 0) :
    (simm w off hf hz &&& 7) = 0 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hszU : w.size < 2 ^ System.Platform.numBits := by unfold superWordsLimit at hz; omega
  have ho4 : (off + 4).toNat = off.toNat + 4 := by
    have h4 : (4 : USize).toNat = 4 := by
      change 4 % USize.size = 4
      exact Nat.mod_eq_of_lt
        (by simpa [USize.size] using (by omega : 4 < 2 ^ System.Platform.numBits))
    rw [USize.toNat_add, h4, Nat.mod_eq_of_lt (by omega)]
  unfold simm
  rw [ByteArray.ugetUInt32LE_eq_bytes, u32_or_bytes_and7]
  have hget0 : w[(off + 4).toNat]'(by omega) = w[off.toNat + 4]'(by omega) := by congr 1
  rw [hget0, h]; rfl

end LeanQbe.T.FastInterp
