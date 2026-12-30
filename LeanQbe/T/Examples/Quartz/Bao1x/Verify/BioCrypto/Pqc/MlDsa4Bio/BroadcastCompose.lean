/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.BroadcastStep

/-!
# 4-Core Broadcast Canonical 19-Wave Execution & Master Kahn Composition
(`BioCrypto.Pqc.MlDsa4Bio.BroadcastCompose`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Terminal Extraction (`BroadcastAllDone`) -/

private theorem bcastAllDone_of_kahn4 (fam : MlDsa4BioBroadcastFam) {bio : BioSystem}
    (h : Kahn4AllDone (bcastRun fam) bio) : BroadcastAllDone fam bio := by
  let L := bcastLayout fam
  have hord : L.orderOk := bcast_orderOk fam
  unfold BcastLayout.orderOk at hord
  rw [Kahn4AllDone, show (⟨(bcastRun fam).lens 0, (bcastRun fam).lens 1,
      (bcastRun fam).lens 2, (bcastRun fam).lens 3⟩ : Vec4 Nat) =
        ⟨L.len0, L.len1, L.len2, L.len3⟩ from rfl] at h
  have hfc := bcast_fifo_closed fam ⟨L.len0, L.len1, L.len2, L.len3⟩
    ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  refine ⟨fun c => imemMatchesDsaImg_of_symMatches
      (.inl (bcast_cert_spec fam c).choose_spec.choose_spec.2.2.2.2.1) (h.2.2.2.1 c),
    ?_, fun fid => ?_, fun c => ?_⟩
  · rw [h.2.2.2.2.2.1]
    dsimp only [bcastRun]
    rw [evBits_mk]
    simp [L, show ¬L.len0 ≤ L.c0Clr87a by omega, show ¬L.len0 ≤ L.c0Clr87b by omega,
      show ¬L.len0 ≤ L.c0Clr78a by omega, show ¬L.len0 ≤ L.c0Clr78b by omega,
      show L.c0Set7b < L.len0 by omega, packEv8]
  · rw [h.2.2.2.2.1 fid]
    unfold Kahn4Run.expectedFifo
    rcases coreId_cases4 fid with rfl | rfl | rfl | rfl
    · rw [hfc.1, hfc.2.2.2.2.1]
      simp [bcastRun, Vec4.get, L, show L.c0Pop0 < L.len0 by omega]
    · rw [hfc.2.1, hfc.2.2.2.2.2.1]
      simp [bcastRun, Vec4.get, L, show L.c0Push1 < L.len0 by omega,
        show L.c1Pop1 < L.len1 by omega]
    · rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
      simp [bcastRun, Vec4.get, L, show L.c1Push2 < L.len1 by omega,
        show L.c2Pop2 < L.len2 by omega]
    · rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
      simp [bcastRun, Vec4.get, L, show L.c2Push3 < L.len2 by omega,
        show L.c3Pop3 < L.len3 by omega]
  · have hm := h.2.2.2.1 c
    obtain ⟨sf, recs, htr, htrp, hx2, hx26, _⟩ := bcast_cert_spec fam c
    have hget : (⟨L.len0, L.len1, L.len2, L.len3⟩ : Vec4 Nat).get c = (bcastRun fam).lens c := by
      rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> rfl
    rw [hget, kahn4_stateAt_end htr] at hm
    exact ⟨hm.2.2.2.2.1.trans htrp, hm.2.2.2.2.2.2.1 .x2 (by decide) (bcastExpectedSp fam) hx2,
      fun hq => hm.2.2.2.2.2.2.2.1 mldsa4Q32 (hx26 hq)⟩

/-! ## 2. Per-Core Wave-Enabledness Helpers & 19-Wave Canonical Execution -/

private theorem bcast_canAdv0 (fam : MlDsa4BioBroadcastFam) (p0 p1 p2 p3 : Nat)
    (hb0 : p0 < (bcastLayout fam).len0) (hb1 : p1 ≤ (bcastLayout fam).len1)
    (hb2 : p2 ≤ (bcastLayout fam).len2) (hb3 : p3 ≤ (bcastLayout fam).len3)
    (hw2a : p0 = (bcastLayout fam).c0W2a → (bcastLayout fam).c3Set2a < p3)
    (hw6a : p0 = (bcastLayout fam).c0W6a → (bcastLayout fam).c3Set6a < p3)
    (hw2b : p0 = (bcastLayout fam).c0W2b → (bcastLayout fam).c3Set2b < p3)
    (hw6b : p0 = (bcastLayout fam).c0W6b → (bcastLayout fam).c3Set6b < p3) :
    (bcastRun fam).coreCanAdvance 0 ⟨p0, p1, p2, p3⟩ := by
  have hord := bcast_orderOk fam
  unfold BcastLayout.orderOk at hord
  have hfc := bcast_fifo_closed fam ⟨p0, p1, p2, p3⟩ ⟨Nat.le_of_lt hb0, hb1, hb2, hb3⟩
  refine ⟨hb0, ?_⟩
  rw [show ({ e0 := p0, e1 := p1, e2 := p2, e3 := p3 } : Vec4 Nat).get 0 = p0 from rfl,
    bcast_ioAt_eq fam 0 p0 hb0]
  rcases expectedIo0_cases (bcastLayout fam) p0 with ⟨h, he⟩ | ⟨h, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
    ⟨h, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩
  all_goals
    rw [he]
    try trivial
  · dsimp only [Kahn4Run.expectedFifo]
    rw [hfc.1, hfc.2.2.2.2.1]
    simp [bcastRun, Vec4.get, show ¬(bcastLayout fam).c0Pop0 < p0 by omega]
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    exact (packEv8_wait_iff ..).2.2.1.mpr (decide_eq_true (h.imp (fun h =>
      ⟨hw2a h, by omega⟩) (fun h => ⟨hw2b h, by omega⟩)))
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    exact (packEv8_wait_iff ..).2.2.2.2.2.2.1.mpr (decide_eq_true (h.imp (fun h =>
      ⟨hw6a h, by omega⟩) (fun h => ⟨hw6b h, by omega⟩)))
  · dsimp only [Kahn4Run.expectedFifo]
    rw [hfc.2.1, hfc.2.2.2.2.2.1]
    by_cases ha : (bcastLayout fam).c0Push1 < p0 <;> by_cases hb : (bcastLayout fam).c1Pop1 < p1 <;>
      simp [bcastRun, Vec4.get, bioFifoDepth, ha, hb]

private theorem bcast_canAdv1 (fam : MlDsa4BioBroadcastFam) (p0 p1 p2 p3 : Nat)
    (hb0 : p0 ≤ (bcastLayout fam).len0) (hb1 : p1 < (bcastLayout fam).len1)
    (hb2 : p2 ≤ (bcastLayout fam).len2) (hb3 : p3 ≤ (bcastLayout fam).len3)
    (hw3a : p1 = (bcastLayout fam).c1W3a → (bcastLayout fam).c0Set3a < p0 ∧
      p0 ≤ (bcastLayout fam).c0Clr78a)
    (hw7a : p1 = (bcastLayout fam).c1W7a → (bcastLayout fam).c0Set7a < p0 ∧
      p0 ≤ (bcastLayout fam).c0Clr87b)
    (hpop : p1 = (bcastLayout fam).c1Pop1 → (bcastLayout fam).c0Push1 < p0)
    (hw3b : p1 = (bcastLayout fam).c1W3b → (bcastLayout fam).c0Set3b < p0 ∧
      p0 ≤ (bcastLayout fam).c0Clr78b)
    (hw7b : p1 = (bcastLayout fam).c1W7b → (bcastLayout fam).c0Set7b < p0) :
    (bcastRun fam).coreCanAdvance 1 ⟨p0, p1, p2, p3⟩ := by
  have hfc := bcast_fifo_closed fam ⟨p0, p1, p2, p3⟩ ⟨hb0, Nat.le_of_lt hb1, hb2, hb3⟩
  refine ⟨hb1, ?_⟩
  rw [show ({ e0 := p0, e1 := p1, e2 := p2, e3 := p3 } : Vec4 Nat).get 1 = p1 from rfl,
    bcast_ioAt_eq fam 1 p1 hb1]
  rcases expectedIo1_cases (bcastLayout fam) p1 with ⟨_, he⟩ | ⟨h, he⟩ | ⟨_, he⟩ | ⟨h, he⟩ |
    ⟨h, he⟩ | ⟨_, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, he | he⟩
  all_goals
    rw [he]
    try trivial
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    exact (packEv8_wait_iff ..).2.2.2.1.mpr (decide_eq_true (h.imp hw3a hw3b))
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    exact (packEv8_wait_iff ..).2.2.2.2.2.2.2.mpr (decide_eq_true (h.imp hw7a hw7b))
  · dsimp only [Kahn4Run.expectedFifo]
    rw [hfc.2.1, hfc.2.2.2.2.2.1]
    simp [bcastRun, Vec4.get, hpop h, show ¬(bcastLayout fam).c1Pop1 < p1 by omega]
  · dsimp only [Kahn4Run.expectedFifo]
    rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
    by_cases ha : (bcastLayout fam).c1Push2 < p1 <;> by_cases hb : (bcastLayout fam).c2Pop2 < p2 <;>
      simp [bcastRun, Vec4.get, bioFifoDepth, ha, hb]

private theorem bcast_canAdv2 (fam : MlDsa4BioBroadcastFam) (p0 p1 p2 p3 : Nat)
    (hb0 : p0 ≤ (bcastLayout fam).len0) (hb1 : p1 ≤ (bcastLayout fam).len1)
    (hb2 : p2 < (bcastLayout fam).len2) (hb3 : p3 ≤ (bcastLayout fam).len3)
    (hw0a : p2 = (bcastLayout fam).c2W0a → (bcastLayout fam).c1Set0a < p1 ∧
      p0 ≤ (bcastLayout fam).c0Clr87a)
    (hw3a : p2 = (bcastLayout fam).c2W3a → (bcastLayout fam).c0Set3a < p0 ∧
      p0 ≤ (bcastLayout fam).c0Clr78a)
    (hw4a : p2 = (bcastLayout fam).c2W4a → (bcastLayout fam).c1Set4a < p1 ∧
      p0 ≤ (bcastLayout fam).c0Clr78a)
    (hw7a : p2 = (bcastLayout fam).c2W7a → (bcastLayout fam).c0Set7a < p0 ∧
      p0 ≤ (bcastLayout fam).c0Clr87b)
    (hpop : p2 = (bcastLayout fam).c2Pop2 → (bcastLayout fam).c1Push2 < p1)
    (hw0b : p2 = (bcastLayout fam).c2W0b → (bcastLayout fam).c1Set0b < p1 ∧
      p0 ≤ (bcastLayout fam).c0Clr87b)
    (hw3b : p2 = (bcastLayout fam).c2W3b → (bcastLayout fam).c0Set3b < p0 ∧
      p0 ≤ (bcastLayout fam).c0Clr78b)
    (hw4b : p2 = (bcastLayout fam).c2W4b → (bcastLayout fam).c1Set4b < p1 ∧
      p0 ≤ (bcastLayout fam).c0Clr78b)
    (hw7b : p2 = (bcastLayout fam).c2W7b → (bcastLayout fam).c0Set7b < p0) :
    (bcastRun fam).coreCanAdvance 2 ⟨p0, p1, p2, p3⟩ := by
  have hfc := bcast_fifo_closed fam ⟨p0, p1, p2, p3⟩ ⟨hb0, hb1, Nat.le_of_lt hb2, hb3⟩
  refine ⟨hb2, ?_⟩
  rw [show ({ e0 := p0, e1 := p1, e2 := p2, e3 := p3 } : Vec4 Nat).get 2 = p2 from rfl,
    bcast_ioAt_eq fam 2 p2 hb2]
  rcases expectedIo2_cases (bcastLayout fam) p2 with ⟨h, he⟩ | ⟨_, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
    ⟨_, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨_, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩
  all_goals
    rw [he]
    try trivial
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    exact (packEv8_wait_iff ..).1.mpr (decide_eq_true (h.imp hw0a hw0b))
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    exact (packEv8_wait_iff ..).2.2.2.1.mpr (decide_eq_true (h.imp hw3a hw3b))
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    exact (packEv8_wait_iff ..).2.2.2.2.1.mpr (decide_eq_true (h.imp hw4a hw4b))
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    exact (packEv8_wait_iff ..).2.2.2.2.2.2.2.mpr (decide_eq_true (h.imp hw7a hw7b))
  · dsimp only [Kahn4Run.expectedFifo]
    rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
    simp [bcastRun, Vec4.get, hpop h, show ¬(bcastLayout fam).c2Pop2 < p2 by omega]
  · dsimp only [Kahn4Run.expectedFifo]
    rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
    by_cases ha : (bcastLayout fam).c2Push3 < p2 <;> by_cases hb : (bcastLayout fam).c3Pop3 < p3 <;>
      simp [bcastRun, Vec4.get, bioFifoDepth, ha, hb]

private theorem bcast_canAdv3 (fam : MlDsa4BioBroadcastFam) (p0 p1 p2 p3 : Nat)
    (hb0 : p0 ≤ (bcastLayout fam).len0) (hb1 : p1 ≤ (bcastLayout fam).len1)
    (hb2 : p2 ≤ (bcastLayout fam).len2) (hb3 : p3 < (bcastLayout fam).len3)
    (hw1a : p3 = (bcastLayout fam).c3W1a → (bcastLayout fam).c2Set1a < p2 ∧
      p0 ≤ (bcastLayout fam).c0Clr87a)
    (hw3a : p3 = (bcastLayout fam).c3W3a → (bcastLayout fam).c0Set3a < p0 ∧
      p0 ≤ (bcastLayout fam).c0Clr78a)
    (hw5a : p3 = (bcastLayout fam).c3W5a → (bcastLayout fam).c2Set5a < p2 ∧
      p0 ≤ (bcastLayout fam).c0Clr78a)
    (hw7a : p3 = (bcastLayout fam).c3W7a → (bcastLayout fam).c0Set7a < p0 ∧
      p0 ≤ (bcastLayout fam).c0Clr87b)
    (hpop : p3 = (bcastLayout fam).c3Pop3 → (bcastLayout fam).c2Push3 < p2)
    (hw1b : p3 = (bcastLayout fam).c3W1b → (bcastLayout fam).c2Set1b < p2 ∧
      p0 ≤ (bcastLayout fam).c0Clr87b)
    (hw3b : p3 = (bcastLayout fam).c3W3b → (bcastLayout fam).c0Set3b < p0 ∧
      p0 ≤ (bcastLayout fam).c0Clr78b)
    (hw5b : p3 = (bcastLayout fam).c3W5b → (bcastLayout fam).c2Set5b < p2 ∧
      p0 ≤ (bcastLayout fam).c0Clr78b)
    (hw7b : p3 = (bcastLayout fam).c3W7b → (bcastLayout fam).c0Set7b < p0) :
    (bcastRun fam).coreCanAdvance 3 ⟨p0, p1, p2, p3⟩ := by
  have hfc := bcast_fifo_closed fam ⟨p0, p1, p2, p3⟩ ⟨hb0, hb1, hb2, Nat.le_of_lt hb3⟩
  refine ⟨hb3, ?_⟩
  rw [show ({ e0 := p0, e1 := p1, e2 := p2, e3 := p3 } : Vec4 Nat).get 3 = p3 from rfl,
    bcast_ioAt_eq fam 3 p3 hb3]
  rcases expectedIo3_cases (bcastLayout fam) p3 with ⟨h, he⟩ | ⟨_, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
    ⟨_, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩
  all_goals
    rw [he]
    try trivial
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    exact (packEv8_wait_iff ..).2.1.mpr (decide_eq_true (h.imp hw1a hw1b))
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    exact (packEv8_wait_iff ..).2.2.2.1.mpr (decide_eq_true (h.imp hw3a hw3b))
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    exact (packEv8_wait_iff ..).2.2.2.2.2.1.mpr (decide_eq_true (h.imp hw5a hw5b))
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    exact (packEv8_wait_iff ..).2.2.2.2.2.2.2.mpr (decide_eq_true (h.imp hw7a hw7b))
  · dsimp only [Kahn4Run.expectedFifo]
    rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
    simp [bcastRun, Vec4.get, hpop h, show ¬(bcastLayout fam).c3Pop3 < p3 by omega]

private theorem bcast_run_canonical (fam : MlDsa4BioBroadcastFam) (clk : BitVec 30)
    {bio : BioSystem} (h0 : Kahn4SysAt (bcastRun fam) ⟨0, 0, 0, 0⟩ bio) :
    (∀ ev ∈ bcastCanonicalEvs fam clk, IsCryptoEnvBioEvent ev) ∧
    BioSystemSteps (bcastCanonicalEvs fam clk) bio (runTrace bio (bcastCanonicalEvs fam clk)) ∧
    Kahn4AllDone (bcastRun fam) (runTrace bio (bcastCanonicalEvs fam clk)) := by
  let L := bcastLayout fam
  have hv := bcastRunValid fam
  have hord : L.orderOk := bcast_orderOk fam
  unfold BcastLayout.orderOk at hord
  refine ⟨fun ev hev => by
      unfold bcastCanonicalEvs at hev
      simp only [List.mem_append, List.mem_replicate] at hev
      repeat (rcases hev with hev | hev)
      all_goals
        rcases hev with ⟨_, rfl⟩
        trivial, ?_⟩
  have hcat : ∀ {evs₁ evs₂ : List BioEvent} {s₀ : BioSystem} {p₁ p₂ : Vec4 Nat},
      (BioSystemSteps evs₁ s₀ (runTrace s₀ evs₁) ∧
        Kahn4SysAt (bcastRun fam) p₁ (runTrace s₀ evs₁)) →
      (∀ s, Kahn4SysAt (bcastRun fam) p₁ s →
        BioSystemSteps evs₂ s (runTrace s evs₂) ∧ Kahn4SysAt (bcastRun fam) p₂ (runTrace s evs₂)) →
      BioSystemSteps (evs₁ ++ evs₂) s₀ (runTrace s₀ (evs₁ ++ evs₂)) ∧
      Kahn4SysAt (bcastRun fam) p₂ (runTrace s₀ (evs₁ ++ evs₂)) := fun h1 h2 => by
    rw [runTrace_append]
    obtain ⟨hs2, hk2⟩ := h2 _ h1.2
    exact ⟨bioSystemSteps_append h1.1 hs2, hk2⟩
  have hgo : ∀ (c : CoreId) (p : Vec4 Nat) (n : Nat) (p' : Vec4 Nat),
      p.set c (p.get c + n) = p' →
      (∀ j, j < n → (bcastRun fam).coreCanAdvance c (p.set c (p.get c + j))) →
      ∀ s, Kahn4SysAt (bcastRun fam) p s →
      BioSystemSteps (List.replicate n (.coreStep c clk)) s
        (runTrace s (List.replicate n (.coreStep c clk))) ∧
      Kahn4SysAt (bcastRun fam) p'
        (runTrace s (List.replicate n (.coreStep c clk))) := fun c p n p' hp hcan s hs =>
    hp ▸ kahn4_run_wave hv c clk n hs hcan
  have s0 : ∀ {evs p0 p1 p2 p3} (q : Nat),
      (BioSystemSteps evs bio (runTrace bio evs) ∧
        Kahn4SysAt (bcastRun fam) ⟨p0, p1, p2, p3⟩ (runTrace bio evs)) →
      (h : p0 ≤ q ∧ q ≤ L.len0 ∧ p1 ≤ L.len1 ∧ p2 ≤ L.len2 ∧ p3 ≤ L.len3 ∧
        (p0 ≤ L.c0W2a → L.c0W2a < q → L.c3Set2a < p3) ∧
        (p0 ≤ L.c0W6a → L.c0W6a < q → L.c3Set6a < p3) ∧
        (p0 ≤ L.c0W2b → L.c0W2b < q → L.c3Set2b < p3) ∧
        (p0 ≤ L.c0W6b → L.c0W6b < q → L.c3Set6b < p3) := by
          repeat all_goals first | intro _ | constructor
          all_goals
            dsimp only [L, bcastRun, BcastLayout.lenOf] at *
            omega) →
      BioSystemSteps (evs ++ List.replicate (q - p0) (.coreStep 0 clk)) bio
        (runTrace bio (evs ++ List.replicate (q - p0) (.coreStep 0 clk))) ∧
      Kahn4SysAt (bcastRun fam) ⟨q, p1, p2, p3⟩
        (runTrace bio (evs ++ List.replicate (q - p0) (.coreStep 0 clk))) :=
    fun q prev h => hcat prev (hgo 0 _ _ _
      (by
        simp [Vec4.get, Vec4.set]
        omega)
      fun j hj => by
        simp only [L, Vec4.get, Vec4.set, Fin.val_zero] at *
        exact bcast_canAdv0 fam _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (fun he => h.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.2 (by omega) (by omega)))
  have s1 : ∀ {evs p0 p1 p2 p3} (q : Nat),
      (BioSystemSteps evs bio (runTrace bio evs) ∧
        Kahn4SysAt (bcastRun fam) ⟨p0, p1, p2, p3⟩ (runTrace bio evs)) →
      (h : p1 ≤ q ∧ p0 ≤ L.len0 ∧ q ≤ L.len1 ∧ p2 ≤ L.len2 ∧ p3 ≤ L.len3 ∧
        (p1 ≤ L.c1W3a → L.c1W3a < q → L.c0Set3a < p0 ∧ p0 ≤ L.c0Clr78a) ∧
        (p1 ≤ L.c1W7a → L.c1W7a < q → L.c0Set7a < p0 ∧ p0 ≤ L.c0Clr87b) ∧
        (p1 ≤ L.c1Pop1 → L.c1Pop1 < q → L.c0Push1 < p0) ∧
        (p1 ≤ L.c1W3b → L.c1W3b < q → L.c0Set3b < p0 ∧ p0 ≤ L.c0Clr78b) ∧
        (p1 ≤ L.c1W7b → L.c1W7b < q → L.c0Set7b < p0) := by
          repeat all_goals first | intro _ | constructor
          all_goals
            dsimp only [L, bcastRun, BcastLayout.lenOf] at *
            omega) →
      BioSystemSteps (evs ++ List.replicate (q - p1) (.coreStep 1 clk)) bio
        (runTrace bio (evs ++ List.replicate (q - p1) (.coreStep 1 clk))) ∧
      Kahn4SysAt (bcastRun fam) ⟨p0, q, p2, p3⟩
        (runTrace bio (evs ++ List.replicate (q - p1) (.coreStep 1 clk))) :=
    fun q prev h => hcat prev (hgo 1 _ _ _
      (by
        simp [Vec4.get, Vec4.set]
        omega)
      fun j hj => by
        simp only [L, Vec4.get, Vec4.set, Fin.val_one] at *
        exact bcast_canAdv1 fam _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (fun he => h.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.2.2 (by omega) (by omega)))
  have s2 : ∀ {evs p0 p1 p2 p3} (q : Nat),
      (BioSystemSteps evs bio (runTrace bio evs) ∧
        Kahn4SysAt (bcastRun fam) ⟨p0, p1, p2, p3⟩ (runTrace bio evs)) →
      (h : p2 ≤ q ∧ p0 ≤ L.len0 ∧ p1 ≤ L.len1 ∧ q ≤ L.len2 ∧ p3 ≤ L.len3 ∧
        (p2 ≤ L.c2W0a → L.c2W0a < q → L.c1Set0a < p1 ∧ p0 ≤ L.c0Clr87a) ∧
        (p2 ≤ L.c2W3a → L.c2W3a < q → L.c0Set3a < p0 ∧ p0 ≤ L.c0Clr78a) ∧
        (p2 ≤ L.c2W4a → L.c2W4a < q → L.c1Set4a < p1 ∧ p0 ≤ L.c0Clr78a) ∧
        (p2 ≤ L.c2W7a → L.c2W7a < q → L.c0Set7a < p0 ∧ p0 ≤ L.c0Clr87b) ∧
        (p2 ≤ L.c2Pop2 → L.c2Pop2 < q → L.c1Push2 < p1) ∧
        (p2 ≤ L.c2W0b → L.c2W0b < q → L.c1Set0b < p1 ∧ p0 ≤ L.c0Clr87b) ∧
        (p2 ≤ L.c2W3b → L.c2W3b < q → L.c0Set3b < p0 ∧ p0 ≤ L.c0Clr78b) ∧
        (p2 ≤ L.c2W4b → L.c2W4b < q → L.c1Set4b < p1 ∧ p0 ≤ L.c0Clr78b) ∧
        (p2 ≤ L.c2W7b → L.c2W7b < q → L.c0Set7b < p0) := by
          repeat all_goals first | intro _ | constructor
          all_goals
            dsimp only [L, bcastRun, BcastLayout.lenOf] at *
            omega) →
      BioSystemSteps (evs ++ List.replicate (q - p2) (.coreStep 2 clk)) bio
        (runTrace bio (evs ++ List.replicate (q - p2) (.coreStep 2 clk))) ∧
      Kahn4SysAt (bcastRun fam) ⟨p0, p1, q, p3⟩
        (runTrace bio (evs ++ List.replicate (q - p2) (.coreStep 2 clk))) :=
    fun q prev h => hcat prev (hgo 2 _ _ _
      (by
        simp [Vec4.get, Vec4.set]
        omega)
      fun j hj => by
        simp only [L, Vec4.get, Vec4.set, Fin.val_two] at *
        exact bcast_canAdv2 fam _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (fun he => h.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.2.2.2.2.2.2 (by omega) (by omega)))
  have s3 : ∀ {evs p0 p1 p2 p3} (q : Nat),
      (BioSystemSteps evs bio (runTrace bio evs) ∧
        Kahn4SysAt (bcastRun fam) ⟨p0, p1, p2, p3⟩ (runTrace bio evs)) →
      (h : p3 ≤ q ∧ p0 ≤ L.len0 ∧ p1 ≤ L.len1 ∧ p2 ≤ L.len2 ∧ q ≤ L.len3 ∧
        (p3 ≤ L.c3W1a → L.c3W1a < q → L.c2Set1a < p2 ∧ p0 ≤ L.c0Clr87a) ∧
        (p3 ≤ L.c3W3a → L.c3W3a < q → L.c0Set3a < p0 ∧ p0 ≤ L.c0Clr78a) ∧
        (p3 ≤ L.c3W5a → L.c3W5a < q → L.c2Set5a < p2 ∧ p0 ≤ L.c0Clr78a) ∧
        (p3 ≤ L.c3W7a → L.c3W7a < q → L.c0Set7a < p0 ∧ p0 ≤ L.c0Clr87b) ∧
        (p3 ≤ L.c3Pop3 → L.c3Pop3 < q → L.c2Push3 < p2) ∧
        (p3 ≤ L.c3W1b → L.c3W1b < q → L.c2Set1b < p2 ∧ p0 ≤ L.c0Clr87b) ∧
        (p3 ≤ L.c3W3b → L.c3W3b < q → L.c0Set3b < p0 ∧ p0 ≤ L.c0Clr78b) ∧
        (p3 ≤ L.c3W5b → L.c3W5b < q → L.c2Set5b < p2 ∧ p0 ≤ L.c0Clr78b) ∧
        (p3 ≤ L.c3W7b → L.c3W7b < q → L.c0Set7b < p0) := by
          repeat all_goals first | intro _ | constructor
          all_goals
            dsimp only [L, bcastRun, BcastLayout.lenOf] at *
            omega) →
      BioSystemSteps (evs ++ List.replicate (q - p3) (.coreStep 3 clk)) bio
        (runTrace bio (evs ++ List.replicate (q - p3) (.coreStep 3 clk))) ∧
      Kahn4SysAt (bcastRun fam) ⟨p0, p1, p2, q⟩
        (runTrace bio (evs ++ List.replicate (q - p3) (.coreStep 3 clk))) :=
    fun q prev h => hcat prev (hgo 3 _ _ _
      (by
        simp [Vec4.get, Vec4.set]
        omega)
      fun j hj => by
        simp only [L, Vec4.get, Vec4.set, show (3 : CoreId).val = 3 from rfl] at *
        exact bcast_canAdv3 fam _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (fun he => h.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega))
          (fun he => h.2.2.2.2.2.2.2.2.2.2.2.2.2 (by omega) (by omega)))
  have w1 := hgo 1 ⟨0, 0, 0, 0⟩ L.c1W3a ⟨0, L.c1W3a, 0, 0⟩ (by simp [Vec4.get, Vec4.set])
    (fun j hj => by
      simp only [L, Vec4.get, Vec4.set, Fin.val_one] at *
      exact bcast_canAdv1 fam _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)) bio h0
  have w19 := s3 L.len3 (s2 L.len2 (s1 L.len1 (s0 L.len0 (s3 L.c3W7b (s2 L.c2W7b (s1 L.c1W7b
    (s0 L.c0W6b (s3 L.c3W3b (s2 L.c2W3b (s1 L.c1W3b (s0 L.c0W2b (s3 L.c3W7a (s2 L.c2W7a
      (s1 L.c1W7a (s0 L.c0W6a (s3 L.c3W3a (s2 L.c2W3a w1)))))))))))))))))
  exact w19

/-! ## 3. Master Broadcast 4-Core Kahn Composition Theorem -/

/-- **Master Broadcast 4-Core Kahn Composition (All 4 Families = 16 Binaries).** -/
theorem broadcast_kahn_compose (fam : MlDsa4BioBroadcastFam)
    {bio0₁ bio0₂ : BioSystem} (clk₁ clk₂ : BitVec 30)
    (hR₁ : CryptoBioReadyState 15#4 (ImemsMatch4 (broadcastImg fam)) bio0₁)
    (hR₂ : CryptoBioReadyState 15#4 (ImemsMatch4 (broadcastImg fam)) bio0₂) :
    let s₁ := feedFifo0 canonicalHaltCmd bio0₁
    let s₂ := feedFifo0 canonicalHaltCmd bio0₂
    let evs₁ := bcastCanonicalEvs fam clk₁
    let evs₂ := bcastCanonicalEvs fam clk₂
    Safely cryptoEnvStepTrans (BroadcastAllDone fam) s₁ ∧
    (∀ (evs : List BioEvent) (bio1 : BioSystem),
      BioSystemSteps evs s₁ bio1 → (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      ImemsMatch4 (broadcastImg fam) bio1.shared.imems ∧
      (∀ c : CoreId, NoQuantumAccess c (bio1.cores.get c) bio1.shared) ∧
      (∀ c w, (w < bcastMinWrW fam ∨ bcastMaxWrW fam ≤ w) → w < 1024 →
        (bio1.shared.imems.get c).readWord (BitVec.ofNat 10 w) =
          (bio0₁.shared.imems.get c).readWord (BitVec.ofNat 10 w))) ∧
    (∀ (tr : Nat → BioSystem) (evs : Nat → BioEvent),
      tr 0 = s₁ → (∀ i, IsCryptoEnvBioEvent (evs i)) →
      (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) → ActiveCoresFair evs 15#4 →
      LeadsTo (fun _ => True) (fun i => BroadcastAllDone fam (tr i))) ∧
    (∀ (evsA evsB : List BioEvent), ScheduleEventsEquiv evsA evsB →
      (∀ ev ∈ evsA, IsCryptoEnvBioEvent ev) →
      ∀ cid : CoreId, bioSysObsTrace cid s₁ evsA = bioSysObsTrace cid s₂ evsB) ∧
    (∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) ∧
    BioSystemSteps evs₁ s₁ (runTrace s₁ evs₁) ∧
    BioSystemSteps evs₂ s₂ (runTrace s₂ evs₂) ∧
    BroadcastAllDone fam (runTrace s₁ evs₁) ∧
    BroadcastAllDone fam (runTrace s₂ evs₂) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) := by
  have hv := bcastRunValid fam
  have hev0 : (bcastRun fam).evBitsOf ⟨0, 0, 0, 0⟩ = 0#24 := by
    dsimp only [bcastRun]
    rw [evBits_mk]
    simp [packEv8]
  have mkInit : ∀ {b0}, CryptoBioReadyState 15#4 (ImemsMatch4 (broadcastImg fam)) b0 →
      Kahn4SysAt (bcastRun fam) ⟨0, 0, 0, 0⟩ (feedFifo0 canonicalHaltCmd b0) := fun hR =>
    kahn4SysAt_of_ready hv hR (fun _ => rfl) hev0 rfl rfl rfl rfl rfl fun fid => by
      rcases coreId_cases4 fid with rfl | rfl | rfl | rfl
      · exact push_empty_entries _ _ (hR.2.2.2.1 0)
      · exact hR.2.2.2.1 1
      · exact hR.2.2.2.1 2
      · exact hR.2.2.2.1 3
  have h0₁ := mkInit hR₁
  have h0₂ := mkInit hR₂
  have hw₁ := bcast_run_canonical fam clk₁ h0₁
  have hw₂ := bcast_run_canonical fam clk₂ h0₂
  refine ⟨safely_weaken (kahn4_safely hv h0₁) (fun _ => bcastAllDone_of_kahn4 fam),
    fun evs bio1 hst hevs =>
      let ⟨⟨_, hp⟩, hnq, hsram⟩ := kahn4_steps_preserve hv h0₁ hst hevs
      ⟨fun c => imemMatchesDsaImg_of_symMatches
        (.inl (bcast_cert_spec fam c).choose_spec.choose_spec.2.2.2.2.1) (hp.2.2.2.1 c), hnq,
          hsram⟩,
    fun tr evs ht0 hEv hStep hFair =>
      leadsTo_weaken (kahn4_fair_terminates hv h0₁ tr evs ht0 hEv hStep hFair)
        (fun _ => bcastAllDone_of_kahn4 fam),
    fun evsA evsB heq hEvA => kahn4_universal_schedule_ct hv h0₁ h0₂ heq hEvA,
    hw₁.1, hw₁.2.1, hw₂.2.1, bcastAllDone_of_kahn4 fam hw₁.2.2,
    bcastAllDone_of_kahn4 fam hw₂.2.2,
    fun st₁ st₂ inp => qImemRam_obs_irrelevant st₁ st₂ inp⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
