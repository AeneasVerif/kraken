/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.BroadcastStep

/-!
# 4-Core Broadcast Canonical 19-Wave Execution & Master Kahn Composition
(`BioCrypto.Pqc.MlDsa4Bio.BroadcastCompose`)

Completes the full 4-core Kahn verification stack (`Safely`, universal SRAM/IMEM framing,
`NoQuantumAccess`, `CoreFair` liveness, universal-schedule `(pc, memAccess, status)` CT,
constructive 19-wave `BioSystemSteps` execution, and `qImemRam_obs_irrelevant`) across ALL
**4** broadcast + dual 2-phase 8-bit barrier families (**16 SHA-256-pinned binaries**):
- `w7_dz_4487_c{0..3}`, `w7_dz_65_c{0..3}`, `w7_check3_c{0..3}`, `w6_uncached4_c{0..3}`.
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
  have hord := bcast_orderOk fam
  unfold BcastLayout.orderOk at hord
  have hL : (⟨(bcastRun fam).lens 0, (bcastRun fam).lens 1, (bcastRun fam).lens 2,
      (bcastRun fam).lens 3⟩ : Vec4 Nat) =
      ⟨(bcastLayout fam).len0, (bcastLayout fam).len1, (bcastLayout fam).len2,
       (bcastLayout fam).len3⟩ := rfl
  rw [Kahn4AllDone, hL] at h
  have hfc := bcast_fifo_closed fam
    ⟨(bcastLayout fam).len0, (bcastLayout fam).len1, (bcastLayout fam).len2,
     (bcastLayout fam).len3⟩ ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  refine ⟨fun c => imemMatchesDsaImg_of_symMatches
      (.inl (bcast_cert_spec fam c).choose_spec.choose_spec.2.2.2.2.1) (h.2.2.2.1 c),
    ?_, fun fid => ?_, fun c => ?_⟩
  · rw [h.2.2.2.2.2.1]
    dsimp only [bcastRun]
    rw [evBits_mk]
    simp [show ¬(bcastLayout fam).len0 ≤ (bcastLayout fam).c0Clr87a by omega,
      show ¬(bcastLayout fam).len0 ≤ (bcastLayout fam).c0Clr87b by omega,
      show ¬(bcastLayout fam).len0 ≤ (bcastLayout fam).c0Clr78a by omega,
      show ¬(bcastLayout fam).len0 ≤ (bcastLayout fam).c0Clr78b by omega,
      show (bcastLayout fam).c0Set7b < (bcastLayout fam).len0 by omega, packEv8]
  · rw [h.2.2.2.2.1 fid]
    unfold Kahn4Run.expectedFifo
    rcases coreId_cases4 fid with rfl | rfl | rfl | rfl
    · rw [hfc.1, hfc.2.2.2.2.1]
      simp [bcastRun, Vec4.get, show (bcastLayout fam).c0Pop0 < (bcastLayout fam).len0 by omega]
    · rw [hfc.2.1, hfc.2.2.2.2.2.1]
      simp [bcastRun, Vec4.get,
        show (bcastLayout fam).c0Push1 < (bcastLayout fam).len0 by omega,
        show (bcastLayout fam).c1Pop1 < (bcastLayout fam).len1 by omega]
    · rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
      simp [bcastRun, Vec4.get,
        show (bcastLayout fam).c1Push2 < (bcastLayout fam).len1 by omega,
        show (bcastLayout fam).c2Pop2 < (bcastLayout fam).len2 by omega]
    · rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
      simp [bcastRun, Vec4.get,
        show (bcastLayout fam).c2Push3 < (bcastLayout fam).len2 by omega,
        show (bcastLayout fam).c3Pop3 < (bcastLayout fam).len3 by omega]
  · have hm := h.2.2.2.1 c
    obtain ⟨sf, recs, htr, htrp, hx2, hx26, _⟩ := bcast_cert_spec fam c
    have hst : (bcastRun fam).stateAt c ((bcastRun fam).lens c) = sf := kahn4_stateAt_end htr
    have hget : (⟨(bcastLayout fam).len0, (bcastLayout fam).len1, (bcastLayout fam).len2,
        (bcastLayout fam).len3⟩ : Vec4 Nat).get c = (bcastRun fam).lens c := by
      rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> rfl
    rw [hget, hst] at hm
    exact ⟨hm.2.2.2.2.1.trans htrp,
      hm.2.2.2.2.2.2.1 .x2 (by decide) (bcastExpectedSp fam) hx2,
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
  have hg : ({ e0 := p0, e1 := p1, e2 := p2, e3 := p3 } : Vec4 Nat).get 0 = p0 := rfl
  rw [hg, bcast_ioAt_eq fam 0 p0 hb0]
  rcases expectedIo0_cases (bcastLayout fam) p0 with ⟨h, he⟩ | ⟨h, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
    ⟨h, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩
  all_goals rw [he]
  · dsimp only [Kahn4Run.expectedFifo]
    rw [hfc.1, hfc.2.2.2.2.1]
    simp [bcastRun, Vec4.get, show ¬(bcastLayout fam).c0Pop0 < p0 by omega]
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    refine (packEv8_wait_iff ..).2.2.1.mpr (decide_eq_true ?_)
    rcases h with h | h
    · exact .inl ⟨hw2a h, by omega⟩
    · exact .inr ⟨hw2b h, by omega⟩
  · trivial
  · trivial
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    refine (packEv8_wait_iff ..).2.2.2.2.2.2.1.mpr (decide_eq_true ?_)
    rcases h with h | h
    · exact .inl ⟨hw6a h, by omega⟩
    · exact .inr ⟨hw6b h, by omega⟩
  · trivial
  · trivial
  · dsimp only [Kahn4Run.expectedFifo]
    rw [hfc.2.1, hfc.2.2.2.2.2.1]
    by_cases ha : (bcastLayout fam).c0Push1 < p0 <;>
      by_cases hb : (bcastLayout fam).c1Pop1 < p1 <;>
      simp [bcastRun, Vec4.get, bioFifoDepth, ha, hb]
  · trivial
  · trivial

private theorem bcast_canAdv1 (fam : MlDsa4BioBroadcastFam) (p0 p1 p2 p3 : Nat)
    (hb0 : p0 ≤ (bcastLayout fam).len0) (hb1 : p1 < (bcastLayout fam).len1)
    (hb2 : p2 ≤ (bcastLayout fam).len2) (hb3 : p3 ≤ (bcastLayout fam).len3)
    (hw3a : p1 = (bcastLayout fam).c1W3a →
      (bcastLayout fam).c0Set3a < p0 ∧ p0 ≤ (bcastLayout fam).c0Clr78a)
    (hw7a : p1 = (bcastLayout fam).c1W7a →
      (bcastLayout fam).c0Set7a < p0 ∧ p0 ≤ (bcastLayout fam).c0Clr87b)
    (hpop : p1 = (bcastLayout fam).c1Pop1 → (bcastLayout fam).c0Push1 < p0)
    (hw3b : p1 = (bcastLayout fam).c1W3b →
      (bcastLayout fam).c0Set3b < p0 ∧ p0 ≤ (bcastLayout fam).c0Clr78b)
    (hw7b : p1 = (bcastLayout fam).c1W7b → (bcastLayout fam).c0Set7b < p0) :
    (bcastRun fam).coreCanAdvance 1 ⟨p0, p1, p2, p3⟩ := by
  have hfc := bcast_fifo_closed fam ⟨p0, p1, p2, p3⟩ ⟨hb0, Nat.le_of_lt hb1, hb2, hb3⟩
  refine ⟨hb1, ?_⟩
  have hg : ({ e0 := p0, e1 := p1, e2 := p2, e3 := p3 } : Vec4 Nat).get 1 = p1 := rfl
  rw [hg, bcast_ioAt_eq fam 1 p1 hb1]
  rcases expectedIo1_cases (bcastLayout fam) p1 with ⟨_, he⟩ | ⟨h, he⟩ | ⟨_, he⟩ | ⟨h, he⟩ |
    ⟨h, he⟩ | ⟨_, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, he | he⟩
  all_goals rw [he]
  · trivial
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    refine (packEv8_wait_iff ..).2.2.2.1.mpr (decide_eq_true ?_)
    rcases h with h | h
    · exact .inl (hw3a h)
    · exact .inr (hw3b h)
  · trivial
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    refine (packEv8_wait_iff ..).2.2.2.2.2.2.2.mpr (decide_eq_true ?_)
    rcases h with h | h
    · exact .inl (hw7a h)
    · exact .inr (hw7b h)
  · dsimp only [Kahn4Run.expectedFifo]
    rw [hfc.2.1, hfc.2.2.2.2.2.1]
    simp [bcastRun, Vec4.get, hpop h, show ¬(bcastLayout fam).c1Pop1 < p1 by omega]
  · dsimp only [Kahn4Run.expectedFifo]
    rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
    by_cases ha : (bcastLayout fam).c1Push2 < p1 <;>
      by_cases hb : (bcastLayout fam).c2Pop2 < p2 <;>
      simp [bcastRun, Vec4.get, bioFifoDepth, ha, hb]
  · trivial
  · trivial

private theorem bcast_canAdv2 (fam : MlDsa4BioBroadcastFam) (p0 p1 p2 p3 : Nat)
    (hb0 : p0 ≤ (bcastLayout fam).len0) (hb1 : p1 ≤ (bcastLayout fam).len1)
    (hb2 : p2 < (bcastLayout fam).len2) (hb3 : p3 ≤ (bcastLayout fam).len3)
    (hw0a : p2 = (bcastLayout fam).c2W0a →
      (bcastLayout fam).c1Set0a < p1 ∧ p0 ≤ (bcastLayout fam).c0Clr87a)
    (hw3a : p2 = (bcastLayout fam).c2W3a →
      (bcastLayout fam).c0Set3a < p0 ∧ p0 ≤ (bcastLayout fam).c0Clr78a)
    (hw4a : p2 = (bcastLayout fam).c2W4a →
      (bcastLayout fam).c1Set4a < p1 ∧ p0 ≤ (bcastLayout fam).c0Clr78a)
    (hw7a : p2 = (bcastLayout fam).c2W7a →
      (bcastLayout fam).c0Set7a < p0 ∧ p0 ≤ (bcastLayout fam).c0Clr87b)
    (hpop : p2 = (bcastLayout fam).c2Pop2 → (bcastLayout fam).c1Push2 < p1)
    (hw0b : p2 = (bcastLayout fam).c2W0b →
      (bcastLayout fam).c1Set0b < p1 ∧ p0 ≤ (bcastLayout fam).c0Clr87b)
    (hw3b : p2 = (bcastLayout fam).c2W3b →
      (bcastLayout fam).c0Set3b < p0 ∧ p0 ≤ (bcastLayout fam).c0Clr78b)
    (hw4b : p2 = (bcastLayout fam).c2W4b →
      (bcastLayout fam).c1Set4b < p1 ∧ p0 ≤ (bcastLayout fam).c0Clr78b)
    (hw7b : p2 = (bcastLayout fam).c2W7b → (bcastLayout fam).c0Set7b < p0) :
    (bcastRun fam).coreCanAdvance 2 ⟨p0, p1, p2, p3⟩ := by
  have hfc := bcast_fifo_closed fam ⟨p0, p1, p2, p3⟩ ⟨hb0, hb1, Nat.le_of_lt hb2, hb3⟩
  refine ⟨hb2, ?_⟩
  have hg : ({ e0 := p0, e1 := p1, e2 := p2, e3 := p3 } : Vec4 Nat).get 2 = p2 := rfl
  rw [hg, bcast_ioAt_eq fam 2 p2 hb2]
  rcases expectedIo2_cases (bcastLayout fam) p2 with ⟨h, he⟩ | ⟨_, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
    ⟨_, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨_, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩
  all_goals rw [he]
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    refine (packEv8_wait_iff ..).1.mpr (decide_eq_true ?_)
    rcases h with h | h
    · exact .inl (hw0a h)
    · exact .inr (hw0b h)
  · trivial
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    refine (packEv8_wait_iff ..).2.2.2.1.mpr (decide_eq_true ?_)
    rcases h with h | h
    · exact .inl (hw3a h)
    · exact .inr (hw3b h)
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    refine (packEv8_wait_iff ..).2.2.2.2.1.mpr (decide_eq_true ?_)
    rcases h with h | h
    · exact .inl (hw4a h)
    · exact .inr (hw4b h)
  · trivial
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    refine (packEv8_wait_iff ..).2.2.2.2.2.2.2.mpr (decide_eq_true ?_)
    rcases h with h | h
    · exact .inl (hw7a h)
    · exact .inr (hw7b h)
  · dsimp only [Kahn4Run.expectedFifo]
    rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
    simp [bcastRun, Vec4.get, hpop h, show ¬(bcastLayout fam).c2Pop2 < p2 by omega]
  · dsimp only [Kahn4Run.expectedFifo]
    rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
    by_cases ha : (bcastLayout fam).c2Push3 < p2 <;>
      by_cases hb : (bcastLayout fam).c3Pop3 < p3 <;>
      simp [bcastRun, Vec4.get, bioFifoDepth, ha, hb]
  · trivial
  · trivial

private theorem bcast_canAdv3 (fam : MlDsa4BioBroadcastFam) (p0 p1 p2 p3 : Nat)
    (hb0 : p0 ≤ (bcastLayout fam).len0) (hb1 : p1 ≤ (bcastLayout fam).len1)
    (hb2 : p2 ≤ (bcastLayout fam).len2) (hb3 : p3 < (bcastLayout fam).len3)
    (hw1a : p3 = (bcastLayout fam).c3W1a →
      (bcastLayout fam).c2Set1a < p2 ∧ p0 ≤ (bcastLayout fam).c0Clr87a)
    (hw3a : p3 = (bcastLayout fam).c3W3a →
      (bcastLayout fam).c0Set3a < p0 ∧ p0 ≤ (bcastLayout fam).c0Clr78a)
    (hw5a : p3 = (bcastLayout fam).c3W5a →
      (bcastLayout fam).c2Set5a < p2 ∧ p0 ≤ (bcastLayout fam).c0Clr78a)
    (hw7a : p3 = (bcastLayout fam).c3W7a →
      (bcastLayout fam).c0Set7a < p0 ∧ p0 ≤ (bcastLayout fam).c0Clr87b)
    (hpop : p3 = (bcastLayout fam).c3Pop3 → (bcastLayout fam).c2Push3 < p2)
    (hw1b : p3 = (bcastLayout fam).c3W1b →
      (bcastLayout fam).c2Set1b < p2 ∧ p0 ≤ (bcastLayout fam).c0Clr87b)
    (hw3b : p3 = (bcastLayout fam).c3W3b →
      (bcastLayout fam).c0Set3b < p0 ∧ p0 ≤ (bcastLayout fam).c0Clr78b)
    (hw5b : p3 = (bcastLayout fam).c3W5b →
      (bcastLayout fam).c2Set5b < p2 ∧ p0 ≤ (bcastLayout fam).c0Clr78b)
    (hw7b : p3 = (bcastLayout fam).c3W7b → (bcastLayout fam).c0Set7b < p0) :
    (bcastRun fam).coreCanAdvance 3 ⟨p0, p1, p2, p3⟩ := by
  have hfc := bcast_fifo_closed fam ⟨p0, p1, p2, p3⟩ ⟨hb0, hb1, hb2, Nat.le_of_lt hb3⟩
  refine ⟨hb3, ?_⟩
  have hg : ({ e0 := p0, e1 := p1, e2 := p2, e3 := p3 } : Vec4 Nat).get 3 = p3 := rfl
  rw [hg, bcast_ioAt_eq fam 3 p3 hb3]
  rcases expectedIo3_cases (bcastLayout fam) p3 with ⟨h, he⟩ | ⟨_, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
    ⟨_, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he | he⟩
  all_goals rw [he]
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    refine (packEv8_wait_iff ..).2.1.mpr (decide_eq_true ?_)
    rcases h with h | h
    · exact .inl (hw1a h)
    · exact .inr (hw1b h)
  · trivial
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    refine (packEv8_wait_iff ..).2.2.2.1.mpr (decide_eq_true ?_)
    rcases h with h | h
    · exact .inl (hw3a h)
    · exact .inr (hw3b h)
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    refine (packEv8_wait_iff ..).2.2.2.2.2.1.mpr (decide_eq_true ?_)
    rcases h with h | h
    · exact .inl (hw5a h)
    · exact .inr (hw5b h)
  · trivial
  · right
    dsimp only [bcastRun]
    rw [evBits_mk]
    refine (packEv8_wait_iff ..).2.2.2.2.2.2.2.mpr (decide_eq_true ?_)
    rcases h with h | h
    · exact .inl (hw7a h)
    · exact .inr (hw7b h)
  · dsimp only [Kahn4Run.expectedFifo]
    rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
    simp [bcastRun, Vec4.get, hpop h, show ¬(bcastLayout fam).c3Pop3 < p3 by omega]
  · trivial
  · trivial

private theorem bcast_run_canonical (fam : MlDsa4BioBroadcastFam) (clk : BitVec 30)
    {bio : BioSystem} (h0 : Kahn4SysAt (bcastRun fam) ⟨0, 0, 0, 0⟩ bio) :
    (∀ ev ∈ bcastCanonicalEvs fam clk, IsCryptoEnvBioEvent ev) ∧
    BioSystemSteps (bcastCanonicalEvs fam clk) bio (runTrace bio (bcastCanonicalEvs fam clk)) ∧
    Kahn4AllDone (bcastRun fam) (runTrace bio (bcastCanonicalEvs fam clk)) := by
  have hv := bcastRunValid fam
  have hord := bcast_orderOk fam
  unfold BcastLayout.orderOk at hord
  have hAllEv : ∀ ev ∈ bcastCanonicalEvs fam clk, IsCryptoEnvBioEvent ev := by
    intro ev hev
    unfold bcastCanonicalEvs at hev
    simp only [List.mem_append, List.mem_replicate] at hev
    rcases hev with ((((((((((((((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
      | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
      | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;>
      trivial
  refine ⟨hAllEv, ?_⟩
  have hcat : ∀ {evs₁ evs₂ : List BioEvent} {s₀ : BioSystem} {p₁ p₂ : Vec4 Nat},
      (BioSystemSteps evs₁ s₀ (runTrace s₀ evs₁) ∧
        Kahn4SysAt (bcastRun fam) p₁ (runTrace s₀ evs₁)) →
      (∀ s, Kahn4SysAt (bcastRun fam) p₁ s →
        BioSystemSteps evs₂ s (runTrace s evs₂) ∧
        Kahn4SysAt (bcastRun fam) p₂ (runTrace s evs₂)) →
      BioSystemSteps (evs₁ ++ evs₂) s₀ (runTrace s₀ (evs₁ ++ evs₂)) ∧
      Kahn4SysAt (bcastRun fam) p₂ (runTrace s₀ (evs₁ ++ evs₂)) := fun h1 h2 => by
    rw [runTrace_append]
    obtain ⟨hs2, hk2⟩ := h2 _ h1.2
    exact ⟨bioSystemSteps_append h1.1 hs2, hk2⟩
  have hgo0 : ∀ (a n b p1 p2 p3 : Nat), a + n = b →
      (∀ j, j < n → (bcastRun fam).coreCanAdvance 0 ⟨a + j, p1, p2, p3⟩) →
      ∀ s, Kahn4SysAt (bcastRun fam) ⟨a, p1, p2, p3⟩ s →
      BioSystemSteps (List.replicate n (.coreStep 0 clk)) s
        (runTrace s (List.replicate n (.coreStep 0 clk))) ∧
      Kahn4SysAt (bcastRun fam) ⟨b, p1, p2, p3⟩
        (runTrace s (List.replicate n (.coreStep 0 clk))) := fun a n b p1 p2 p3 hab hcan s hs => by
    have hw := kahn4_run_wave hv 0 clk n hs hcan
    simpa [Vec4.get, Vec4.set, hab] using hw
  have hgo1 : ∀ (p0 a n b p2 p3 : Nat), a + n = b →
      (∀ j, j < n → (bcastRun fam).coreCanAdvance 1 ⟨p0, a + j, p2, p3⟩) →
      ∀ s, Kahn4SysAt (bcastRun fam) ⟨p0, a, p2, p3⟩ s →
      BioSystemSteps (List.replicate n (.coreStep 1 clk)) s
        (runTrace s (List.replicate n (.coreStep 1 clk))) ∧
      Kahn4SysAt (bcastRun fam) ⟨p0, b, p2, p3⟩
        (runTrace s (List.replicate n (.coreStep 1 clk))) := fun p0 a n b p2 p3 hab hcan s hs => by
    have hw := kahn4_run_wave hv 1 clk n hs hcan
    simpa [Vec4.get, Vec4.set, hab] using hw
  have hgo2 : ∀ (p0 p1 a n b p3 : Nat), a + n = b →
      (∀ j, j < n → (bcastRun fam).coreCanAdvance 2 ⟨p0, p1, a + j, p3⟩) →
      ∀ s, Kahn4SysAt (bcastRun fam) ⟨p0, p1, a, p3⟩ s →
      BioSystemSteps (List.replicate n (.coreStep 2 clk)) s
        (runTrace s (List.replicate n (.coreStep 2 clk))) ∧
      Kahn4SysAt (bcastRun fam) ⟨p0, p1, b, p3⟩
        (runTrace s (List.replicate n (.coreStep 2 clk))) := fun p0 p1 a n b p3 hab hcan s hs => by
    have hw := kahn4_run_wave hv 2 clk n hs hcan
    simpa [Vec4.get, Vec4.set, hab] using hw
  have hgo3 : ∀ (p0 p1 p2 a n b : Nat), a + n = b →
      (∀ j, j < n → (bcastRun fam).coreCanAdvance 3 ⟨p0, p1, p2, a + j⟩) →
      ∀ s, Kahn4SysAt (bcastRun fam) ⟨p0, p1, p2, a⟩ s →
      BioSystemSteps (List.replicate n (.coreStep 3 clk)) s
        (runTrace s (List.replicate n (.coreStep 3 clk))) ∧
      Kahn4SysAt (bcastRun fam) ⟨p0, p1, p2, b⟩
        (runTrace s (List.replicate n (.coreStep 3 clk))) := fun p0 p1 p2 a n b hab hcan s hs => by
    have hw := kahn4_run_wave hv 3 clk n hs hcan
    simpa [Vec4.get, Vec4.set, hab] using hw
  have w1 := hgo1 0 0 (bcastLayout fam).c1W3a (bcastLayout fam).c1W3a 0 0 (Nat.zero_add _)
    (fun j hj => bcast_canAdv1 fam 0 (0 + j) 0 0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)) bio h0
  have w2 := hcat w1 (hgo2 0 (bcastLayout fam).c1W3a 0 (bcastLayout fam).c2W3a
    (bcastLayout fam).c2W3a 0 (Nat.zero_add _)
    (fun j hj => bcast_canAdv2 fam 0 (bcastLayout fam).c1W3a (0 + j) 0 (by omega) (by omega)
      (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)))
  have w3 := hcat w2 (hgo3 0 (bcastLayout fam).c1W3a (bcastLayout fam).c2W3a 0
    (bcastLayout fam).c3W3a (bcastLayout fam).c3W3a (Nat.zero_add _)
    (fun j hj => bcast_canAdv3 fam 0 (bcastLayout fam).c1W3a (bcastLayout fam).c2W3a (0 + j)
      (by omega) (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  have w4 := hcat w3 (hgo0 0 (bcastLayout fam).c0W6a (bcastLayout fam).c0W6a
    (bcastLayout fam).c1W3a (bcastLayout fam).c2W3a (bcastLayout fam).c3W3a (Nat.zero_add _)
    (fun j hj => bcast_canAdv0 fam (0 + j) (bcastLayout fam).c1W3a (bcastLayout fam).c2W3a
      (bcastLayout fam).c3W3a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)))
  have w5 := hcat w4 (hgo1 (bcastLayout fam).c0W6a (bcastLayout fam).c1W3a
    ((bcastLayout fam).c1W7a - (bcastLayout fam).c1W3a) (bcastLayout fam).c1W7a
    (bcastLayout fam).c2W3a (bcastLayout fam).c3W3a (by omega)
    (fun j hj => bcast_canAdv1 fam (bcastLayout fam).c0W6a ((bcastLayout fam).c1W3a + j)
      (bcastLayout fam).c2W3a (bcastLayout fam).c3W3a (by omega) (by omega) (by omega) (by omega)
      (fun _ => ⟨by omega, by omega⟩) (by omega) (by omega) (by omega) (by omega)))
  have w6 := hcat w5 (hgo2 (bcastLayout fam).c0W6a (bcastLayout fam).c1W7a
    (bcastLayout fam).c2W3a ((bcastLayout fam).c2W7a - (bcastLayout fam).c2W3a)
    (bcastLayout fam).c2W7a (bcastLayout fam).c3W3a (by omega)
    (fun j hj => bcast_canAdv2 fam (bcastLayout fam).c0W6a (bcastLayout fam).c1W7a
      ((bcastLayout fam).c2W3a + j) (bcastLayout fam).c3W3a (by omega) (by omega) (by omega)
      (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  have w7 := hcat w6 (hgo3 (bcastLayout fam).c0W6a (bcastLayout fam).c1W7a
    (bcastLayout fam).c2W7a (bcastLayout fam).c3W3a
    ((bcastLayout fam).c3W7a - (bcastLayout fam).c3W3a) (bcastLayout fam).c3W7a (by omega)
    (fun j hj => bcast_canAdv3 fam (bcastLayout fam).c0W6a (bcastLayout fam).c1W7a
      (bcastLayout fam).c2W7a ((bcastLayout fam).c3W3a + j) (by omega) (by omega) (by omega)
      (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  have w8 := hcat w7 (hgo0 (bcastLayout fam).c0W6a
    ((bcastLayout fam).c0W2b - (bcastLayout fam).c0W6a) (bcastLayout fam).c0W2b
    (bcastLayout fam).c1W7a (bcastLayout fam).c2W7a (bcastLayout fam).c3W7a (by omega)
    (fun j hj => bcast_canAdv0 fam ((bcastLayout fam).c0W6a + j) (bcastLayout fam).c1W7a
      (bcastLayout fam).c2W7a (bcastLayout fam).c3W7a (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)))
  have w9 := hcat w8 (hgo1 (bcastLayout fam).c0W2b (bcastLayout fam).c1W7a
    ((bcastLayout fam).c1W3b - (bcastLayout fam).c1W7a) (bcastLayout fam).c1W3b
    (bcastLayout fam).c2W7a (bcastLayout fam).c3W7a (by omega)
    (fun j hj => bcast_canAdv1 fam (bcastLayout fam).c0W2b ((bcastLayout fam).c1W7a + j)
      (bcastLayout fam).c2W7a (bcastLayout fam).c3W7a (by omega) (by omega) (by omega) (by omega)
      (by omega) (fun _ => ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)))
  have w10 := hcat w9 (hgo2 (bcastLayout fam).c0W2b (bcastLayout fam).c1W3b
    (bcastLayout fam).c2W7a ((bcastLayout fam).c2W3b - (bcastLayout fam).c2W7a)
    (bcastLayout fam).c2W3b (bcastLayout fam).c3W7a (by omega)
    (fun j hj => bcast_canAdv2 fam (bcastLayout fam).c0W2b (bcastLayout fam).c1W3b
      ((bcastLayout fam).c2W7a + j) (bcastLayout fam).c3W7a (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩) (by omega)
      (fun _ => ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)))
  have w11 := hcat w10 (hgo3 (bcastLayout fam).c0W2b (bcastLayout fam).c1W3b
    (bcastLayout fam).c2W3b (bcastLayout fam).c3W7a
    ((bcastLayout fam).c3W3b - (bcastLayout fam).c3W7a) (bcastLayout fam).c3W3b (by omega)
    (fun j hj => bcast_canAdv3 fam (bcastLayout fam).c0W2b (bcastLayout fam).c1W3b
      (bcastLayout fam).c2W3b ((bcastLayout fam).c3W7a + j) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩) (by omega)
      (fun _ => ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)))
  have w12 := hcat w11 (hgo0 (bcastLayout fam).c0W2b
    ((bcastLayout fam).c0W6b - (bcastLayout fam).c0W2b) (bcastLayout fam).c0W6b
    (bcastLayout fam).c1W3b (bcastLayout fam).c2W3b (bcastLayout fam).c3W3b (by omega)
    (fun j hj => bcast_canAdv0 fam ((bcastLayout fam).c0W2b + j) (bcastLayout fam).c1W3b
      (bcastLayout fam).c2W3b (bcastLayout fam).c3W3b (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)))
  have w13 := hcat w12 (hgo1 (bcastLayout fam).c0W6b (bcastLayout fam).c1W3b
    ((bcastLayout fam).c1W7b - (bcastLayout fam).c1W3b) (bcastLayout fam).c1W7b
    (bcastLayout fam).c2W3b (bcastLayout fam).c3W3b (by omega)
    (fun j hj => bcast_canAdv1 fam (bcastLayout fam).c0W6b ((bcastLayout fam).c1W3b + j)
      (bcastLayout fam).c2W3b (bcastLayout fam).c3W3b (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩) (by omega)))
  have w14 := hcat w13 (hgo2 (bcastLayout fam).c0W6b (bcastLayout fam).c1W7b
    (bcastLayout fam).c2W3b ((bcastLayout fam).c2W7b - (bcastLayout fam).c2W3b)
    (bcastLayout fam).c2W7b (bcastLayout fam).c3W3b (by omega)
    (fun j hj => bcast_canAdv2 fam (bcastLayout fam).c0W6b (bcastLayout fam).c1W7b
      ((bcastLayout fam).c2W3b + j) (bcastLayout fam).c3W3b (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (by omega)))
  have w15 := hcat w14 (hgo3 (bcastLayout fam).c0W6b (bcastLayout fam).c1W7b
    (bcastLayout fam).c2W7b (bcastLayout fam).c3W3b
    ((bcastLayout fam).c3W7b - (bcastLayout fam).c3W3b) (bcastLayout fam).c3W7b (by omega)
    (fun j hj => bcast_canAdv3 fam (bcastLayout fam).c0W6b (bcastLayout fam).c1W7b
      (bcastLayout fam).c2W7b ((bcastLayout fam).c3W3b + j) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (by omega)))
  have w16 := hcat w15 (hgo0 (bcastLayout fam).c0W6b
    ((bcastLayout fam).len0 - (bcastLayout fam).c0W6b) (bcastLayout fam).len0
    (bcastLayout fam).c1W7b (bcastLayout fam).c2W7b (bcastLayout fam).c3W7b (by omega)
    (fun j hj => bcast_canAdv0 fam ((bcastLayout fam).c0W6b + j) (bcastLayout fam).c1W7b
      (bcastLayout fam).c2W7b (bcastLayout fam).c3W7b (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)))
  have w17 := hcat w16 (hgo1 (bcastLayout fam).len0 (bcastLayout fam).c1W7b
    ((bcastLayout fam).len1 - (bcastLayout fam).c1W7b) (bcastLayout fam).len1
    (bcastLayout fam).c2W7b (bcastLayout fam).c3W7b (by omega)
    (fun j hj => bcast_canAdv1 fam (bcastLayout fam).len0 ((bcastLayout fam).c1W7b + j)
      (bcastLayout fam).c2W7b (bcastLayout fam).c3W7b (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)))
  have w18 := hcat w17 (hgo2 (bcastLayout fam).len0 (bcastLayout fam).len1
    (bcastLayout fam).c2W7b ((bcastLayout fam).len2 - (bcastLayout fam).c2W7b)
    (bcastLayout fam).len2 (bcastLayout fam).c3W7b (by omega)
    (fun j hj => bcast_canAdv2 fam (bcastLayout fam).len0 (bcastLayout fam).len1
      ((bcastLayout fam).c2W7b + j) (bcastLayout fam).c3W7b (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)))
  have w19 := hcat w18 (hgo3 (bcastLayout fam).len0 (bcastLayout fam).len1
    (bcastLayout fam).len2 (bcastLayout fam).c3W7b
    ((bcastLayout fam).len3 - (bcastLayout fam).c3W7b) (bcastLayout fam).len3 (by omega)
    (fun j hj => bcast_canAdv3 fam (bcastLayout fam).len0 (bcastLayout fam).len1
      (bcastLayout fam).len2 ((bcastLayout fam).c3W7b + j) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)))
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
    fun evs bio1 hst hevs => ?_,
    fun tr evs ht0 hEv hStep hFair =>
      leadsTo_weaken (kahn4_fair_terminates hv h0₁ tr evs ht0 hEv hStep hFair)
        (fun _ => bcastAllDone_of_kahn4 fam),
    fun evsA evsB heq hEvA => kahn4_universal_schedule_ct hv h0₁ h0₂ heq hEvA,
    hw₁.1, hw₁.2.1, hw₂.2.1, bcastAllDone_of_kahn4 fam hw₁.2.2,
    bcastAllDone_of_kahn4 fam hw₂.2.2,
    fun st₁ st₂ inp => qImemRam_obs_irrelevant st₁ st₂ inp⟩
  obtain ⟨⟨p, hp⟩, hnq, hsram⟩ := kahn4_steps_preserve hv h0₁ hst hevs
  exact ⟨fun c => imemMatchesDsaImg_of_symMatches
      (.inl (bcast_cert_spec fam c).choose_spec.choose_spec.2.2.2.2.1) (hp.2.2.2.1 c), hnq, hsram⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
