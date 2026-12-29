/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.KahnHelpers

/-!
# Broadcast Protocol Core Model, FIFO Closed Form & Event-Bit Transition (`MlDsa4Bio.BroadcastBase`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Broadcast Protocol Model & 16-Binary Reflective Certificate -/

def BcastLayout.expectedIo (L : BcastLayout) (c : CoreId) (k : Nat) : DsaStepIo :=
  match c.val with
  | 0 =>
    if k == L.c0Pop0 then .fifoPop 0 canonicalHaltCmd
    else if k == L.c0W2a || k == L.c0W2b then .evWait 0x04#32
    else if k == L.c0Clr87a || k == L.c0Clr87b then .evClr 0x87#24
    else if k == L.c0Set3a || k == L.c0Set3b then .evSet 0x08#24
    else if k == L.c0W6a || k == L.c0W6b then .evWait 0x40#32
    else if k == L.c0Clr78a || k == L.c0Clr78b then .evClr 0x78#24
    else if k == L.c0Set7a || k == L.c0Set7b then .evSet 0x80#24
    else if k == L.c0Push1 then .fifoPush 1 canonicalHaltCmd
    else if k + 1 == L.len0 then .halt
    else .pure
  | 1 =>
    if k == L.c1Set0a || k == L.c1Set0b then .evSet 0x01#24
    else if k == L.c1W3a || k == L.c1W3b then .evWait 0x08#32
    else if k == L.c1Set4a || k == L.c1Set4b then .evSet 0x10#24
    else if k == L.c1W7a || k == L.c1W7b then .evWait 0x80#32
    else if k == L.c1Pop1 then .fifoPop 1 canonicalHaltCmd
    else if k == L.c1Push2 then .fifoPush 2 canonicalHaltCmd
    else if k + 1 == L.len1 then .halt
    else .pure
  | 2 =>
    if k == L.c2W0a || k == L.c2W0b then .evWait 0x01#32
    else if k == L.c2Set1a || k == L.c2Set1b then .evSet 0x02#24
    else if k == L.c2W3a || k == L.c2W3b then .evWait 0x08#32
    else if k == L.c2W4a || k == L.c2W4b then .evWait 0x10#32
    else if k == L.c2Set5a || k == L.c2Set5b then .evSet 0x20#24
    else if k == L.c2W7a || k == L.c2W7b then .evWait 0x80#32
    else if k == L.c2Pop2 then .fifoPop 2 canonicalHaltCmd
    else if k == L.c2Push3 then .fifoPush 3 canonicalHaltCmd
    else if k + 1 == L.len2 then .halt
    else .pure
  | _ =>
    if k == L.c3W1a || k == L.c3W1b then .evWait 0x02#32
    else if k == L.c3Set2a || k == L.c3Set2b then .evSet 0x04#24
    else if k == L.c3W3a || k == L.c3W3b then .evWait 0x08#32
    else if k == L.c3W5a || k == L.c3W5b then .evWait 0x20#32
    else if k == L.c3Set6a || k == L.c3Set6b then .evSet 0x40#24
    else if k == L.c3W7a || k == L.c3W7b then .evWait 0x80#32
    else if k == L.c3Pop3 then .fifoPop 3 canonicalHaltCmd
    else if k + 1 == L.len3 then .halt
    else .pure

def BcastLayout.lenOf (L : BcastLayout) (c : CoreId) : Nat :=
  match c.val with | 0 => L.len0 | 1 => L.len1 | 2 => L.len2 | _ => L.len3

def BcastLayout.evBits (L : BcastLayout) (p : Vec4 Nat) : BitVec 24 :=
  let p0 := p.get 0
  let p1 := p.get 1
  let p2 := p.get 2
  let p3 := p.get 3
  packEv8
    (decide ((L.c1Set0a < p1 ∧ p0 ≤ L.c0Clr87a) ∨ (L.c1Set0b < p1 ∧ p0 ≤ L.c0Clr87b)))
    (decide ((L.c2Set1a < p2 ∧ p0 ≤ L.c0Clr87a) ∨ (L.c2Set1b < p2 ∧ p0 ≤ L.c0Clr87b)))
    (decide ((L.c3Set2a < p3 ∧ p0 ≤ L.c0Clr87a) ∨ (L.c3Set2b < p3 ∧ p0 ≤ L.c0Clr87b)))
    (decide ((L.c0Set3a < p0 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c0Set3b < p0 ∧ p0 ≤ L.c0Clr78b)))
    (decide ((L.c1Set4a < p1 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c1Set4b < p1 ∧ p0 ≤ L.c0Clr78b)))
    (decide ((L.c2Set5a < p2 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c2Set5b < p2 ∧ p0 ≤ L.c0Clr78b)))
    (decide ((L.c3Set6a < p3 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c3Set6b < p3 ∧ p0 ≤ L.c0Clr78b)))
    (decide ((L.c0Set7a < p0 ∧ p0 ≤ L.c0Clr87b) ∨ (L.c0Set7b < p0)))

def BcastLayout.vecOk (L : BcastLayout) (p : Vec4 Nat) : Prop :=
  let p0 := p.get 0
  let p1 := p.get 1
  let p2 := p.get 2
  let p3 := p.get 3
  p0 ≤ L.len0 ∧ p1 ≤ L.len1 ∧ p2 ≤ L.len2 ∧ p3 ≤ L.len3 ∧
  (L.c2W0a < p2 → L.c1Set0a < p1) ∧ (L.c3W1a < p3 → L.c2Set1a < p2) ∧
  (L.c0W2a < p0 → L.c3Set2a < p3) ∧
  (L.c1W3a < p1 → L.c0Set3a < p0) ∧ (L.c2W3a < p2 → L.c0Set3a < p0) ∧
  (L.c3W3a < p3 → L.c0Set3a < p0) ∧
  (L.c2W4a < p2 → L.c1Set4a < p1) ∧ (L.c3W5a < p3 → L.c2Set5a < p2) ∧
  (L.c0W6a < p0 → L.c3Set6a < p3) ∧
  (L.c1W7a < p1 → L.c0Set7a < p0) ∧ (L.c2W7a < p2 → L.c0Set7a < p0) ∧
  (L.c3W7a < p3 → L.c0Set7a < p0) ∧
  (L.c1Pop1 < p1 → L.c0Push1 < p0) ∧ (L.c2Pop2 < p2 → L.c1Push2 < p1) ∧
  (L.c3Pop3 < p3 → L.c2Push3 < p2) ∧
  (L.c2W0b < p2 → L.c1Set0b < p1) ∧ (L.c3W1b < p3 → L.c2Set1b < p2) ∧
  (L.c0W2b < p0 → L.c3Set2b < p3) ∧
  (L.c1W3b < p1 → L.c0Set3b < p0) ∧ (L.c2W3b < p2 → L.c0Set3b < p0) ∧
  (L.c3W3b < p3 → L.c0Set3b < p0) ∧
  (L.c2W4b < p2 → L.c1Set4b < p1) ∧ (L.c3W5b < p3 → L.c2Set5b < p2) ∧
  (L.c0W6b < p0 → L.c3Set6b < p3) ∧
  (L.c1W7b < p1 → L.c0Set7b < p0) ∧ (L.c2W7b < p2 → L.c0Set7b < p0) ∧
  (L.c3W7b < p3 → L.c0Set7b < p0)

def BcastLayout.orderOk (L : BcastLayout) : Prop :=
  L.c0Pop0 < L.c0W2a ∧ L.c0W2a < L.c0Clr87a ∧ L.c0Clr87a < L.c0Set3a ∧
  L.c0Set3a < L.c0W6a ∧ L.c0W6a < L.c0Clr78a ∧ L.c0Clr78a < L.c0Set7a ∧
  L.c0Set7a < L.c0Push1 ∧ L.c0Push1 < L.c0W2b ∧ L.c0W2b < L.c0Clr87b ∧
  L.c0Clr87b < L.c0Set3b ∧ L.c0Set3b < L.c0W6b ∧ L.c0W6b < L.c0Clr78b ∧
  L.c0Clr78b < L.c0Set7b ∧ L.c0Set7b + 1 < L.len0 ∧
  L.c1Set0a < L.c1W3a ∧ L.c1W3a < L.c1Set4a ∧ L.c1Set4a < L.c1W7a ∧
  L.c1W7a < L.c1Pop1 ∧ L.c1Pop1 < L.c1Push2 ∧ L.c1Push2 < L.c1Set0b ∧
  L.c1Set0b < L.c1W3b ∧ L.c1W3b < L.c1Set4b ∧ L.c1Set4b < L.c1W7b ∧ L.c1W7b + 1 < L.len1 ∧
  L.c2W0a < L.c2Set1a ∧ L.c2Set1a < L.c2W3a ∧ L.c2W3a < L.c2W4a ∧
  L.c2W4a < L.c2Set5a ∧ L.c2Set5a < L.c2W7a ∧ L.c2W7a < L.c2Pop2 ∧
  L.c2Pop2 < L.c2Push3 ∧ L.c2Push3 < L.c2W0b ∧ L.c2W0b < L.c2Set1b ∧
  L.c2Set1b < L.c2W3b ∧ L.c2W3b < L.c2W4b ∧ L.c2W4b < L.c2Set5b ∧
  L.c2Set5b < L.c2W7b ∧ L.c2W7b + 1 < L.len2 ∧
  L.c3W1a < L.c3Set2a ∧ L.c3Set2a < L.c3W3a ∧ L.c3W3a < L.c3W5a ∧
  L.c3W5a < L.c3Set6a ∧ L.c3Set6a < L.c3W7a ∧ L.c3W7a < L.c3Pop3 ∧
  L.c3Pop3 < L.c3W1b ∧ L.c3W1b < L.c3Set2b ∧ L.c3Set2b < L.c3W3b ∧
  L.c3W3b < L.c3W5b ∧ L.c3W5b < L.c3Set6b ∧ L.c3Set6b < L.c3W7b ∧ L.c3W7b + 1 < L.len3

def bcastRun (fam : MlDsa4BioBroadcastFam) : Kahn4Run where
  imgs := broadcastImg fam
  minWrW := fun _ => bcastMinWrW fam
  maxWrW := fun _ => bcastMaxWrW fam
  initState := fun _ => {}
  pops := fun _ => [canonicalHaltCmd]
  lens := (bcastLayout fam).lenOf
  prod := daisyChainProducer
  initFifos := fun fid => if fid == 0 then [canonicalHaltCmd] else []
  evBitsOf := (bcastLayout fam).evBits
  vecOk := (bcastLayout fam).vecOk

private def checkBcastCore (fam : MlDsa4BioBroadcastFam) (c : CoreId) : Bool :=
  match evalDsaTrace (broadcastImg fam c) (bcastMinWrW fam) (bcastMaxWrW fam)
      ((bcastLayout fam).lenOf c) {} [canonicalHaltCmd] with
  | none => false
  | some (sf, recs) =>
    sf.trapped &&
    sf.x2 == some (bcastExpectedSp fam) &&
    (!bcastPinsQ fam || sf.x26 == some mldsa4Q32) &&
    (broadcastImg fam c).imageBytes / 4 ≤ bcastMinWrW fam &&
    bcastMaxWrW fam ≤ 1024 &&
    (List.range ((bcastLayout fam).lenOf c)).all
      (fun k => traceIoAt recs k == (bcastLayout fam).expectedIo c k) &&
    (bcastRun fam).checkKeyUnique c

private theorem bcast_core_cert (fam : MlDsa4BioBroadcastFam) (c : CoreId) :
    checkBcastCore fam c = true := by
  cases fam <;> rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide +kernel

theorem bcast_orderOk (fam : MlDsa4BioBroadcastFam) : (bcastLayout fam).orderOk := by
  unfold BcastLayout.orderOk bcastLayout
  cases fam <;> decide

theorem bcast_cert_spec (fam : MlDsa4BioBroadcastFam) (c : CoreId) :
    ∃ sf recs,
      evalDsaTrace (broadcastImg fam c) (bcastMinWrW fam) (bcastMaxWrW fam)
        ((bcastLayout fam).lenOf c) {} [canonicalHaltCmd] = some (sf, recs) ∧
      sf.trapped = true ∧ sf.x2 = some (bcastExpectedSp fam) ∧
      (bcastPinsQ fam = true → sf.x26 = some mldsa4Q32) ∧
      (broadcastImg fam c).imageBytes / 4 ≤ bcastMinWrW fam ∧ bcastMaxWrW fam ≤ 1024 ∧
      (∀ k, k < (bcastRun fam).lens c →
        (bcastRun fam).ioAt c k = (bcastLayout fam).expectedIo c k) ∧
      (bcastRun fam).checkKeyUnique c = true := by
  have hc := bcast_core_cert fam c
  unfold checkBcastCore at hc
  cases htr : evalDsaTrace (broadcastImg fam c) (bcastMinWrW fam) (bcastMaxWrW fam)
      ((bcastLayout fam).lenOf c) {} [canonicalHaltCmd] with
  | none =>
    rw [htr] at hc
    cases hc
  | some res =>
    rcases res with ⟨sf, recs⟩
    rw [htr] at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
      decide_eq_true_eq] at hc
    refine ⟨sf, recs, rfl, hc.1.1.1.1.1.1, hc.1.1.1.1.1.2,
      fun hq => hc.1.1.1.1.2.resolve_left (by simp [hq]), hc.1.1.1.2, hc.1.1.2, fun k hk => ?_,
      hc.2⟩
    rw [kahn4_ioAt_eq htr]
    exact beq_iff_eq.mp (List.all_eq_true.mp hc.1.2 k (List.mem_range.mpr hk))

theorem bcast_ioAt_eq (fam : MlDsa4BioBroadcastFam) (c : CoreId) (k : Nat)
    (hk : k < (bcastRun fam).lens c) :
    (bcastRun fam).ioAt c k = (bcastLayout fam).expectedIo c k :=
  (bcast_cert_spec fam c).choose_spec.choose_spec.2.2.2.2.2.2.1 k hk

/-! ## 2. O(1) Per-Core Expected-IO Case Splitters -/

theorem expectedIo0_cases (L : BcastLayout) (k : Nat) :
    (k = L.c0Pop0 ∧ L.expectedIo 0 k = .fifoPop 0 canonicalHaltCmd) ∨
    ((k = L.c0W2a ∨ k = L.c0W2b) ∧ L.expectedIo 0 k = .evWait 0x04#32) ∨
    ((k = L.c0Clr87a ∨ k = L.c0Clr87b) ∧ L.expectedIo 0 k = .evClr 0x87#24) ∨
    ((k = L.c0Set3a ∨ k = L.c0Set3b) ∧ L.expectedIo 0 k = .evSet 0x08#24) ∨
    ((k = L.c0W6a ∨ k = L.c0W6b) ∧ L.expectedIo 0 k = .evWait 0x40#32) ∨
    ((k = L.c0Clr78a ∨ k = L.c0Clr78b) ∧ L.expectedIo 0 k = .evClr 0x78#24) ∨
    ((k = L.c0Set7a ∨ k = L.c0Set7b) ∧ L.expectedIo 0 k = .evSet 0x80#24) ∨
    (k = L.c0Push1 ∧ L.expectedIo 0 k = .fifoPush 1 canonicalHaltCmd) ∨
    (k ≠ L.c0Pop0 ∧ k ≠ L.c0W2a ∧ k ≠ L.c0W2b ∧ k ≠ L.c0Clr87a ∧ k ≠ L.c0Clr87b ∧
     k ≠ L.c0Set3a ∧ k ≠ L.c0Set3b ∧ k ≠ L.c0W6a ∧ k ≠ L.c0W6b ∧ k ≠ L.c0Clr78a ∧
     k ≠ L.c0Clr78b ∧ k ≠ L.c0Set7a ∧ k ≠ L.c0Set7b ∧ k ≠ L.c0Push1 ∧
     (L.expectedIo 0 k = .halt ∨ L.expectedIo 0 k = .pure)) := by
  unfold BcastLayout.expectedIo
  dsimp only [Fin.val_zero]
  repeat (split <;> first | grind | skip)

theorem expectedIo1_cases (L : BcastLayout) (k : Nat) :
    ((k = L.c1Set0a ∨ k = L.c1Set0b) ∧ L.expectedIo 1 k = .evSet 0x01#24) ∨
    ((k = L.c1W3a ∨ k = L.c1W3b) ∧ L.expectedIo 1 k = .evWait 0x08#32) ∨
    ((k = L.c1Set4a ∨ k = L.c1Set4b) ∧ L.expectedIo 1 k = .evSet 0x10#24) ∨
    ((k = L.c1W7a ∨ k = L.c1W7b) ∧ L.expectedIo 1 k = .evWait 0x80#32) ∨
    (k = L.c1Pop1 ∧ L.expectedIo 1 k = .fifoPop 1 canonicalHaltCmd) ∨
    (k = L.c1Push2 ∧ L.expectedIo 1 k = .fifoPush 2 canonicalHaltCmd) ∨
    (k ≠ L.c1Set0a ∧ k ≠ L.c1Set0b ∧ k ≠ L.c1W3a ∧ k ≠ L.c1W3b ∧ k ≠ L.c1Set4a ∧
     k ≠ L.c1Set4b ∧ k ≠ L.c1W7a ∧ k ≠ L.c1W7b ∧ k ≠ L.c1Pop1 ∧ k ≠ L.c1Push2 ∧
     (L.expectedIo 1 k = .halt ∨ L.expectedIo 1 k = .pure)) := by
  unfold BcastLayout.expectedIo
  grind

theorem expectedIo2_cases (L : BcastLayout) (k : Nat) :
    ((k = L.c2W0a ∨ k = L.c2W0b) ∧ L.expectedIo 2 k = .evWait 0x01#32) ∨
    ((k = L.c2Set1a ∨ k = L.c2Set1b) ∧ L.expectedIo 2 k = .evSet 0x02#24) ∨
    ((k = L.c2W3a ∨ k = L.c2W3b) ∧ L.expectedIo 2 k = .evWait 0x08#32) ∨
    ((k = L.c2W4a ∨ k = L.c2W4b) ∧ L.expectedIo 2 k = .evWait 0x10#32) ∨
    ((k = L.c2Set5a ∨ k = L.c2Set5b) ∧ L.expectedIo 2 k = .evSet 0x20#24) ∨
    ((k = L.c2W7a ∨ k = L.c2W7b) ∧ L.expectedIo 2 k = .evWait 0x80#32) ∨
    (k = L.c2Pop2 ∧ L.expectedIo 2 k = .fifoPop 2 canonicalHaltCmd) ∨
    (k = L.c2Push3 ∧ L.expectedIo 2 k = .fifoPush 3 canonicalHaltCmd) ∨
    (k ≠ L.c2W0a ∧ k ≠ L.c2W0b ∧ k ≠ L.c2Set1a ∧ k ≠ L.c2Set1b ∧ k ≠ L.c2W3a ∧ k ≠ L.c2W3b ∧
     k ≠ L.c2W4a ∧ k ≠ L.c2W4b ∧ k ≠ L.c2Set5a ∧ k ≠ L.c2Set5b ∧ k ≠ L.c2W7a ∧ k ≠ L.c2W7b ∧
     k ≠ L.c2Pop2 ∧ k ≠ L.c2Push3 ∧
     (L.expectedIo 2 k = .halt ∨ L.expectedIo 2 k = .pure)) := by
  unfold BcastLayout.expectedIo
  dsimp only [Fin.val_two]
  repeat (split <;> first | grind | skip)

theorem expectedIo3_cases (L : BcastLayout) (k : Nat) :
    ((k = L.c3W1a ∨ k = L.c3W1b) ∧ L.expectedIo 3 k = .evWait 0x02#32) ∨
    ((k = L.c3Set2a ∨ k = L.c3Set2b) ∧ L.expectedIo 3 k = .evSet 0x04#24) ∨
    ((k = L.c3W3a ∨ k = L.c3W3b) ∧ L.expectedIo 3 k = .evWait 0x08#32) ∨
    ((k = L.c3W5a ∨ k = L.c3W5b) ∧ L.expectedIo 3 k = .evWait 0x20#32) ∨
    ((k = L.c3Set6a ∨ k = L.c3Set6b) ∧ L.expectedIo 3 k = .evSet 0x40#24) ∨
    ((k = L.c3W7a ∨ k = L.c3W7b) ∧ L.expectedIo 3 k = .evWait 0x80#32) ∨
    (k = L.c3Pop3 ∧ L.expectedIo 3 k = .fifoPop 3 canonicalHaltCmd) ∨
    (k ≠ L.c3W1a ∧ k ≠ L.c3W1b ∧ k ≠ L.c3Set2a ∧ k ≠ L.c3Set2b ∧ k ≠ L.c3W3a ∧ k ≠ L.c3W3b ∧
     k ≠ L.c3W5a ∧ k ≠ L.c3W5b ∧ k ≠ L.c3Set6a ∧ k ≠ L.c3Set6b ∧ k ≠ L.c3W7a ∧ k ≠ L.c3W7b ∧
     k ≠ L.c3Pop3 ∧ (L.expectedIo 3 k = .halt ∨ L.expectedIo 3 k = .pure)) := by
  unfold BcastLayout.expectedIo
  rw [show (3 : CoreId).val = 3 from rfl]
  repeat (split <;> first | grind | skip)

/-! ## 3. Closed-Form FIFO, Causal Partial Order & O(1) Event-Bit Transition -/

theorem bcast_fifo_closed (fam : MlDsa4BioBroadcastFam) (p : Vec4 Nat)
    (hbd : p.get 0 ≤ (bcastLayout fam).len0 ∧ p.get 1 ≤ (bcastLayout fam).len1 ∧
      p.get 2 ≤ (bcastLayout fam).len2 ∧ p.get 3 ≤ (bcastLayout fam).len3) :
    let R := bcastRun fam
    let L := bcastLayout fam
    R.pushedOn 0 p = [] ∧
    R.pushedOn 1 p = (if L.c0Push1 < p.get 0 then [canonicalHaltCmd] else []) ∧
    R.pushedOn 2 p = (if L.c1Push2 < p.get 1 then [canonicalHaltCmd] else []) ∧
    R.pushedOn 3 p = (if L.c2Push3 < p.get 2 then [canonicalHaltCmd] else []) ∧
    R.poppedOn 0 p = (if L.c0Pop0 < p.get 0 then 1 else 0) ∧
    R.poppedOn 1 p = (if L.c1Pop1 < p.get 1 then 1 else 0) ∧
    R.poppedOn 2 p = (if L.c2Pop2 < p.get 2 then 1 else 0) ∧
    R.poppedOn 3 p = (if L.c3Pop3 < p.get 3 then 1 else 0) := by
  have hord := bcast_orderOk fam
  unfold BcastLayout.orderOk at hord
  have hL0 : (bcastRun fam).lens 0 = (bcastLayout fam).len0 := rfl
  have hL1 : (bcastRun fam).lens 1 = (bcastLayout fam).len1 := rfl
  have hL2 : (bcastRun fam).lens 2 = (bcastLayout fam).len2 := rfl
  have hL3 : (bcastRun fam).lens 3 = (bcastLayout fam).len3 := rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply filterMap_single
    intro k hk
    rw [bcast_ioAt_eq fam 0 k (by omega)]
    rcases expectedIo0_cases (bcastLayout fam) k with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
      ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨h, he⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hne, he | he⟩
    all_goals rw [he]
    all_goals first | simp [h] | simp [hne] | simp [show k ≠ (bcastLayout fam).c0Push1 by omega]
  · apply filterMap_single
    intro k hk
    rw [bcast_ioAt_eq fam 1 k (by omega)]
    rcases expectedIo1_cases (bcastLayout fam) k with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
      ⟨_, he⟩ | ⟨h, he⟩ | ⟨_, _, _, _, _, _, _, _, _, hne, he | he⟩
    all_goals rw [he]
    all_goals first | simp [h] | simp [hne] | simp [show k ≠ (bcastLayout fam).c1Push2 by omega]
  · apply filterMap_single
    intro k hk
    rw [bcast_ioAt_eq fam 2 k (by omega)]
    rcases expectedIo2_cases (bcastLayout fam) k with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
      ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨h, he⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hne, he | he⟩
    all_goals rw [he]
    all_goals first | simp [h] | simp [hne] | simp [show k ≠ (bcastLayout fam).c2Push3 by omega]
  · apply countP_single
    intro k hk
    rw [bcast_ioAt_eq fam 0 k (by omega)]
    rcases expectedIo0_cases (bcastLayout fam) k with ⟨h, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
      ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
      ⟨hne, _, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩
    all_goals rw [he]
    all_goals first | simp [h] | simp [hne] | simp [show k ≠ (bcastLayout fam).c0Pop0 by omega]
  · apply countP_single
    intro k hk
    rw [bcast_ioAt_eq fam 1 k (by omega)]
    rcases expectedIo1_cases (bcastLayout fam) k with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
      ⟨h, he⟩ | ⟨_, he⟩ | ⟨_, _, _, _, _, _, _, _, hne, _, he | he⟩
    all_goals rw [he]
    all_goals first | simp [h] | simp [hne] | simp [show k ≠ (bcastLayout fam).c1Pop1 by omega]
  · apply countP_single
    intro k hk
    rw [bcast_ioAt_eq fam 2 k (by omega)]
    rcases expectedIo2_cases (bcastLayout fam) k with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
      ⟨_, he⟩ | ⟨_, he⟩ | ⟨h, he⟩ | ⟨_, he⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, hne, _, he | he⟩
    all_goals rw [he]
    all_goals first | simp [h] | simp [hne] | simp [show k ≠ (bcastLayout fam).c2Pop2 by omega]
  · apply countP_single
    intro k hk
    rw [bcast_ioAt_eq fam 3 k (by omega)]
    rcases expectedIo3_cases (bcastLayout fam) k with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
      ⟨_, he⟩ | ⟨_, he⟩ | ⟨h, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hne, he | he⟩
    all_goals rw [he]
    all_goals first | simp [h] | simp [hne] | simp [show k ≠ (bcastLayout fam).c3Pop3 by omega]

theorem evBits_mk (L : BcastLayout) (p0 p1 p2 p3 : Nat) :
    L.evBits ⟨p0, p1, p2, p3⟩ = packEv8
      (decide ((L.c1Set0a < p1 ∧ p0 ≤ L.c0Clr87a) ∨ (L.c1Set0b < p1 ∧ p0 ≤ L.c0Clr87b)))
      (decide ((L.c2Set1a < p2 ∧ p0 ≤ L.c0Clr87a) ∨ (L.c2Set1b < p2 ∧ p0 ≤ L.c0Clr87b)))
      (decide ((L.c3Set2a < p3 ∧ p0 ≤ L.c0Clr87a) ∨ (L.c3Set2b < p3 ∧ p0 ≤ L.c0Clr87b)))
      (decide ((L.c0Set3a < p0 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c0Set3b < p0 ∧ p0 ≤ L.c0Clr78b)))
      (decide ((L.c1Set4a < p1 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c1Set4b < p1 ∧ p0 ≤ L.c0Clr78b)))
      (decide ((L.c2Set5a < p2 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c2Set5b < p2 ∧ p0 ≤ L.c0Clr78b)))
      (decide ((L.c3Set6a < p3 ∧ p0 ≤ L.c0Clr78a) ∨ (L.c3Set6b < p3 ∧ p0 ≤ L.c0Clr78b)))
      (decide ((L.c0Set7a < p0 ∧ p0 ≤ L.c0Clr87b) ∨ (L.c0Set7b < p0))) := rfl

private theorem evBits_step0_neq (L : BcastLayout) (p0 p1 p2 p3 : Nat)
    (a1 : p0 ≠ L.c0Clr87a) (a2 : p0 ≠ L.c0Clr87b) (a3 : p0 ≠ L.c0Set3a) (a4 : p0 ≠ L.c0Set3b)
    (a5 : p0 ≠ L.c0Clr78a) (a6 : p0 ≠ L.c0Clr78b) (a7 : p0 ≠ L.c0Set7a) (a8 : p0 ≠ L.c0Set7b) :
    L.evBits ⟨p0 + 1, p1, p2, p3⟩ = L.evBits ⟨p0, p1, p2, p3⟩ := by
  rw [evBits_mk, evBits_mk]
  congr 1 <;> exact decide_eq_decide.mpr (by omega)

private theorem evBits_step0 (L : BcastLayout) (hord : L.orderOk) (p0 p1 p2 p3 : Nat)
    (hok : L.vecOk ⟨p0, p1, p2, p3⟩) :
    match L.expectedIo 0 p0 with
    | .evSet m24 => L.evBits ⟨p0 + 1, p1, p2, p3⟩ = L.evBits ⟨p0, p1, p2, p3⟩ ||| m24
    | .evClr m24 => L.evBits ⟨p0 + 1, p1, p2, p3⟩ = L.evBits ⟨p0, p1, p2, p3⟩ &&& ~~~m24
    | _ => L.evBits ⟨p0 + 1, p1, p2, p3⟩ = L.evBits ⟨p0, p1, p2, p3⟩ := by
  unfold BcastLayout.orderOk at hord
  rcases hord with ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13,
    _, o15, o16, o17, o18, o19, _, _, _, _,
    _, _, o26, o27, o28, o29, o30, o31, o32, o33, o34, o35, o36, _,
    _, _, o40, o41, o42, o43, o44, o45, o46, o47, o48, o49, _⟩
  have h1w : L.c1W3a < L.c1Set0b ∧ L.c1W7a < L.c1Set4b := by omega
  have h2w : L.c2W3a < L.c2Set1b ∧ L.c2W7a < L.c2Set5b := by omega
  have h3w : L.c3W3a < L.c3Set2b ∧ L.c3W7a < L.c3Set6b := by omega
  clear o15 o16 o17 o18 o19 o26 o27 o28 o29 o30 o31 o32 o33 o34 o35 o36
    o40 o41 o42 o43 o44 o45 o46 o47 o48 o49
  rcases hok with ⟨_, _, _, _, _, _, _, h1w3a, h2w3a, h3w3a, _, _, _, h1w7a, h2w7a, h3w7a, _⟩
  simp only [Vec4.get, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : CoreId).val = 3 from rfl] at h1w3a h2w3a h3w3a h1w7a h2w7a h3w7a
  rcases expectedIo0_cases L p0 with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
    ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
    ⟨_, _, _, h3a, h3b, h4a, h4b, _, _, h6a, h6b, h7a, h7b, _, he | he⟩
  all_goals
    rw [he]
    dsimp only
    try exact (evBits_step0_neq L p0 p1 p2 p3
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · have h4f : p1 ≤ L.c1Set0b ∨ p0 = L.c0Clr87b :=
      h.imp (fun h => by
        have : ¬L.c1W3a < p1 := fun hc => by
          have := h1w3a hc
          omega
        omega) id
    have h5f : p2 ≤ L.c2Set1b ∨ p0 = L.c0Clr87b :=
      h.imp (fun h => by
        have : ¬L.c2W3a < p2 := fun hc => by
          have := h2w3a hc
          omega
        omega) id
    have h6f : p3 ≤ L.c3Set2b ∨ p0 = L.c0Clr87b :=
      h.imp (fun h => by
        have : ¬L.c3W3a < p3 := fun hc => by
          have := h3w3a hc
          omega
        omega) id
    clear h1w3a h2w3a h3w3a h1w7a h2w7a h3w7a h1w h2w h3w
    rw [evBits_mk, evBits_mk, (packEv8_or_bit ..).2.2.2.2.2.2.2.2.1]
    congr 1 <;> first | exact decide_eq_false (by omega) | exact decide_eq_decide.mpr (by omega)
  · clear h1w3a h2w3a h3w3a h1w7a h2w7a h3w7a h1w h2w h3w
    rw [evBits_mk, evBits_mk, (packEv8_or_bit ..).2.2.2.1]
    congr 1 <;> first | exact decide_eq_true (by omega) | exact decide_eq_decide.mpr (by omega)
  · have h4f : p1 ≤ L.c1Set4b ∨ p0 = L.c0Clr78b :=
      h.imp (fun h => by
        have : ¬L.c1W7a < p1 := fun hc => by
          have := h1w7a hc
          omega
        omega) id
    have h5f : p2 ≤ L.c2Set5b ∨ p0 = L.c0Clr78b :=
      h.imp (fun h => by
        have : ¬L.c2W7a < p2 := fun hc => by
          have := h2w7a hc
          omega
        omega) id
    have h6f : p3 ≤ L.c3Set6b ∨ p0 = L.c0Clr78b :=
      h.imp (fun h => by
        have : ¬L.c3W7a < p3 := fun hc => by
          have := h3w7a hc
          omega
        omega) id
    clear h1w3a h2w3a h3w3a h1w7a h2w7a h3w7a h1w h2w h3w
    rw [evBits_mk, evBits_mk, (packEv8_or_bit ..).2.2.2.2.2.2.2.2.2]
    congr 1 <;> first | exact decide_eq_false (by omega) | exact decide_eq_decide.mpr (by omega)
  · clear h1w3a h2w3a h3w3a h1w7a h2w7a h3w7a h1w h2w h3w
    rw [evBits_mk, evBits_mk, (packEv8_or_bit ..).2.2.2.2.2.2.2.1]
    congr 1 <;> first | exact decide_eq_true (by omega) | exact decide_eq_decide.mpr (by omega)

private theorem evBits_step1 (L : BcastLayout) (hord : L.orderOk) (p0 p1 p2 p3 : Nat)
    (hok : L.vecOk ⟨p0, p1, p2, p3⟩) :
    match L.expectedIo 1 p1 with
    | .evSet m24 => L.evBits ⟨p0, p1 + 1, p2, p3⟩ = L.evBits ⟨p0, p1, p2, p3⟩ ||| m24
    | .evClr m24 => L.evBits ⟨p0, p1 + 1, p2, p3⟩ = L.evBits ⟨p0, p1, p2, p3⟩ &&& ~~~m24
    | _ => L.evBits ⟨p0, p1 + 1, p2, p3⟩ = L.evBits ⟨p0, p1, p2, p3⟩ := by
  unfold BcastLayout.orderOk at hord
  rcases hok with ⟨_, _, _, _, h2w0a, h3w1a, h0w2a, _, _, _, h2w4a, h3w5a, h0w6a, _, _, _, _, _, _,
    h2w0b, h3w1b, h0w2b, _, _, _, h2w4b, h3w5b, h0w6b, _⟩
  simp only [Vec4.get, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : CoreId).val = 3 from rfl]
    at h2w0a h3w1a h0w2a h2w4a h3w5a h0w6a h2w0b h3w1b h0w2b h2w4b h3w5b h0w6b
  have hneq : p1 ≠ L.c1Set0a → p1 ≠ L.c1Set0b → p1 ≠ L.c1Set4a → p1 ≠ L.c1Set4b →
      L.evBits ⟨p0, p1 + 1, p2, p3⟩ = L.evBits ⟨p0, p1, p2, p3⟩ := fun _ _ _ _ => by
    rw [evBits_mk, evBits_mk]
    congr 1 <;> exact decide_eq_decide.mpr (by omega)
  rcases expectedIo1_cases L p1 with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
    ⟨h, he⟩ | ⟨h, he⟩ | ⟨a1, a2, _, _, a3, a4, _, _, _, _, he | he⟩
  all_goals
    rw [he]
    dsimp only
    try exact hneq (by omega) (by omega) (by omega) (by omega)
  · have hp0 : (p1 = L.c1Set0a ∧ p0 ≤ L.c0Clr87a) ∨ (p1 = L.c1Set0b ∧ p0 ≤ L.c0Clr87b) :=
      h.imp (fun h => ⟨h, Classical.byContradiction fun _ => by
          have := h0w2a (by omega)
          have := h3w1a (by omega)
          have := h2w0a (by omega)
          omega⟩)
        (fun h => ⟨h, Classical.byContradiction fun _ => by
          have := h0w2b (by omega)
          have := h3w1b (by omega)
          have := h2w0b (by omega)
          omega⟩)
    rw [evBits_mk, evBits_mk, (packEv8_or_bit ..).1]
    congr 1 <;> first | exact decide_eq_true (by omega) | exact decide_eq_decide.mpr (by omega)
  · have hp0 : (p1 = L.c1Set4a ∧ p0 ≤ L.c0Clr78a) ∨ (p1 = L.c1Set4b ∧ p0 ≤ L.c0Clr78b) :=
      h.imp (fun h => ⟨h, Classical.byContradiction fun _ => by
          have := h0w6a (by omega)
          have := h3w5a (by omega)
          have := h2w4a (by omega)
          omega⟩)
        (fun h => ⟨h, Classical.byContradiction fun _ => by
          have := h0w6b (by omega)
          have := h3w5b (by omega)
          have := h2w4b (by omega)
          omega⟩)
    rw [evBits_mk, evBits_mk, (packEv8_or_bit ..).2.2.2.2.1]
    congr 1 <;> first | exact decide_eq_true (by omega) | exact decide_eq_decide.mpr (by omega)

private theorem evBits_step2 (L : BcastLayout) (hord : L.orderOk) (p0 p1 p2 p3 : Nat)
    (hok : L.vecOk ⟨p0, p1, p2, p3⟩) :
    match L.expectedIo 2 p2 with
    | .evSet m24 => L.evBits ⟨p0, p1, p2 + 1, p3⟩ = L.evBits ⟨p0, p1, p2, p3⟩ ||| m24
    | .evClr m24 => L.evBits ⟨p0, p1, p2 + 1, p3⟩ = L.evBits ⟨p0, p1, p2, p3⟩ &&& ~~~m24
    | _ => L.evBits ⟨p0, p1, p2 + 1, p3⟩ = L.evBits ⟨p0, p1, p2, p3⟩ := by
  unfold BcastLayout.orderOk at hord
  rcases hok with ⟨_, _, _, _, _, h3w1a, h0w2a, _, _, _, _, h3w5a, h0w6a, _, _, _, _, _, _,
    _, h3w1b, h0w2b, _, _, _, _, h3w5b, h0w6b, _⟩
  simp only [Vec4.get, Fin.val_zero, Fin.val_two, show (3 : CoreId).val = 3 from rfl]
    at h3w1a h0w2a h3w5a h0w6a h3w1b h0w2b h3w5b h0w6b
  have hneq : p2 ≠ L.c2Set1a → p2 ≠ L.c2Set1b → p2 ≠ L.c2Set5a → p2 ≠ L.c2Set5b →
      L.evBits ⟨p0, p1, p2 + 1, p3⟩ = L.evBits ⟨p0, p1, p2, p3⟩ := fun _ _ _ _ => by
    rw [evBits_mk, evBits_mk]
    congr 1 <;> exact decide_eq_decide.mpr (by omega)
  rcases expectedIo2_cases L p2 with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
    ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
    ⟨_, _, a1, a2, _, _, _, _, a3, a4, _, _, _, _, he | he⟩
  all_goals
    rw [he]
    dsimp only
    try exact hneq (by omega) (by omega) (by omega) (by omega)
  · have hp0 : (p2 = L.c2Set1a ∧ p0 ≤ L.c0Clr87a) ∨ (p2 = L.c2Set1b ∧ p0 ≤ L.c0Clr87b) :=
      h.imp (fun h => ⟨h, Classical.byContradiction fun _ => by
          have := h0w2a (by omega)
          have := h3w1a (by omega)
          omega⟩)
        (fun h => ⟨h, Classical.byContradiction fun _ => by
          have := h0w2b (by omega)
          have := h3w1b (by omega)
          omega⟩)
    rw [evBits_mk, evBits_mk, (packEv8_or_bit ..).2.1]
    congr 1 <;> first | exact decide_eq_true (by omega) | exact decide_eq_decide.mpr (by omega)
  · have hp0 : (p2 = L.c2Set5a ∧ p0 ≤ L.c0Clr78a) ∨ (p2 = L.c2Set5b ∧ p0 ≤ L.c0Clr78b) :=
      h.imp (fun h => ⟨h, Classical.byContradiction fun _ => by
          have := h0w6a (by omega)
          have := h3w5a (by omega)
          omega⟩)
        (fun h => ⟨h, Classical.byContradiction fun _ => by
          have := h0w6b (by omega)
          have := h3w5b (by omega)
          omega⟩)
    rw [evBits_mk, evBits_mk, (packEv8_or_bit ..).2.2.2.2.2.1]
    congr 1 <;> first | exact decide_eq_true (by omega) | exact decide_eq_decide.mpr (by omega)

private theorem evBits_step3 (L : BcastLayout) (hord : L.orderOk) (p0 p1 p2 p3 : Nat)
    (hok : L.vecOk ⟨p0, p1, p2, p3⟩) :
    match L.expectedIo 3 p3 with
    | .evSet m24 => L.evBits ⟨p0, p1, p2, p3 + 1⟩ = L.evBits ⟨p0, p1, p2, p3⟩ ||| m24
    | .evClr m24 => L.evBits ⟨p0, p1, p2, p3 + 1⟩ = L.evBits ⟨p0, p1, p2, p3⟩ &&& ~~~m24
    | _ => L.evBits ⟨p0, p1, p2, p3 + 1⟩ = L.evBits ⟨p0, p1, p2, p3⟩ := by
  unfold BcastLayout.orderOk at hord
  rcases hok with ⟨_, _, _, _, _, _, h0w2a, _, _, _, _, _, h0w6a, _, _, _, _, _, _,
    _, _, h0w2b, _, _, _, _, _, h0w6b, _⟩
  simp only [Vec4.get, Fin.val_zero,
    show (3 : CoreId).val = 3 from rfl] at h0w2a h0w6a h0w2b h0w6b
  have hneq : p3 ≠ L.c3Set2a → p3 ≠ L.c3Set2b → p3 ≠ L.c3Set6a → p3 ≠ L.c3Set6b →
      L.evBits ⟨p0, p1, p2, p3 + 1⟩ = L.evBits ⟨p0, p1, p2, p3⟩ := fun _ _ _ _ => by
    rw [evBits_mk, evBits_mk]
    congr 1 <;> exact decide_eq_decide.mpr (by omega)
  rcases expectedIo3_cases L p3 with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
    ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨_, _, a1, a2, _, _, _, _, a3, a4, _, _, _, he | he⟩
  all_goals
    rw [he]
    dsimp only
    try exact hneq (by omega) (by omega) (by omega) (by omega)
  · have hp0 : (p3 = L.c3Set2a ∧ p0 ≤ L.c0Clr87a) ∨ (p3 = L.c3Set2b ∧ p0 ≤ L.c0Clr87b) :=
      h.imp (fun h => ⟨h, Classical.byContradiction fun _ => by
          have := h0w2a (by omega)
          omega⟩)
        (fun h => ⟨h, Classical.byContradiction fun _ => by
          have := h0w2b (by omega)
          omega⟩)
    rw [evBits_mk, evBits_mk, (packEv8_or_bit ..).2.2.1]
    congr 1 <;> first | exact decide_eq_true (by omega) | exact decide_eq_decide.mpr (by omega)
  · have hp0 : (p3 = L.c3Set6a ∧ p0 ≤ L.c0Clr78a) ∨ (p3 = L.c3Set6b ∧ p0 ≤ L.c0Clr78b) :=
      h.imp (fun h => ⟨h, Classical.byContradiction fun _ => by
          have := h0w6a (by omega)
          omega⟩)
        (fun h => ⟨h, Classical.byContradiction fun _ => by
          have := h0w6b (by omega)
          omega⟩)
    rw [evBits_mk, evBits_mk, (packEv8_or_bit ..).2.2.2.2.2.2.1]
    congr 1 <;> first | exact decide_eq_true (by omega) | exact decide_eq_decide.mpr (by omega)

theorem bcast_evStep (fam : MlDsa4BioBroadcastFam) (p : Vec4 Nat) (c : CoreId)
    (hok : (bcastLayout fam).vecOk p) (hcan : (bcastRun fam).coreCanAdvance c p) :
    match (bcastRun fam).ioAt c (p.get c) with
    | .evSet m24 => (bcastLayout fam).evBits (p.set c (p.get c + 1)) =
        (bcastLayout fam).evBits p ||| m24
    | .evClr m24 => (bcastLayout fam).evBits (p.set c (p.get c + 1)) =
        (bcastLayout fam).evBits p &&& ~~~m24
    | _ => (bcastLayout fam).evBits (p.set c (p.get c + 1)) = (bcastLayout fam).evBits p := by
  rw [bcast_ioAt_eq fam c (p.get c) hcan.1]
  rcases p with ⟨p0, p1, p2, p3⟩
  rcases coreId_cases4 c with rfl | rfl | rfl | rfl
  · exact evBits_step0 (bcastLayout fam) (bcast_orderOk fam) p0 p1 p2 p3 hok
  · exact evBits_step1 (bcastLayout fam) (bcast_orderOk fam) p0 p1 p2 p3 hok
  · exact evBits_step2 (bcastLayout fam) (bcast_orderOk fam) p0 p1 p2 p3 hok
  · exact evBits_step3 (bcastLayout fam) (bcast_orderOk fam) p0 p1 p2 p3 hok

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
