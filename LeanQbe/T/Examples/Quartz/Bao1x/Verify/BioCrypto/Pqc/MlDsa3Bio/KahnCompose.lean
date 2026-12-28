/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.ObsCtKit

/-!
# 3-Core Kahn Composition for `w5_ovl3` & `lane3_v5` (`Pqc.MlDsa3Bio.KahnCompose`)

Composes concrete per-core `CoreIoExec` proofs onto `BioSystem` with `StateEq3` (Core `3`,
FIFO `3`, `extMem`, `filter` untouched) and exact secret-independent `corePcTrace`:
1. **`w5_ovl3_c{0,1,2}` + `w5_ovl3_probe` (59/71-step 3-Core Self-DMA Kahn Broadcast):**
   - `ovl3_kahn_load_exec`: 59-step self-DMA broadcast for ANY 4-word payload `(w0, w1, w2, w3)`,
     exact `corePcTrace` across all 4 cores, and `StateEq3`.
   - `ovl3_kahn_probe_exec`: 71-step self-DMA broadcast + dynamic execution of `w5_ovl3_probe`,
     reaching `Ovl3ProbeDone` with `StateEq3`.
2. **`lane3_v5_c{0,1,2}` (156-step 3-Core Barrier-Synchronized Halt):**
   - `lane3_kahn_halt_exec`: executes `_start`, `ev[6]`, `barrier_3core` ×2, FIFO command pop +
     unpack, and clean halt trap on all 3 cores for ANY arbitrary secret 24-bit flag triple
     `flags : Lane3 → BitVec 24`, reaching `Lane3HaltDone` with `StateEq3`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

@[expose] public section

/-! ## 1. Shared Schedule, Opaque Wave Abstraction, & FIFO Helpers -/

/-- Convenience constructor for `n` zero-clock `.coreStep cid 0#30` events. -/
def coreRunEvs (cid : CoreId) (n : Nat) : List BioEvent :=
  (List.replicate n 0#30).map fun clk => .coreStep cid clk

theorem coreRunEvs_all_crypto (cid : CoreId) (n : Nat) :
    ∀ ev ∈ coreRunEvs cid n, IsCryptoEnvBioEvent ev := by
  intro ev hm
  simp only [coreRunEvs, List.mem_map, List.mem_replicate] at hm
  rcases hm with ⟨_, _, rfl⟩
  trivial

theorem bioSteps_trans {e₁ e₂ : List BioEvent} {s₀ s₁ s₂ : BioSystem}
    (h₁ : BioSystemSteps e₁ s₀ s₁) (h₂ : BioSystemSteps e₂ s₁ s₂) :
    BioSystemSteps (e₁ ++ e₂) s₀ s₂ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

/-- Lift any Cluster-`012` `CoreIoExec` into an opaque post-wave `BioSystem` FVar `s'`,
avoiding nested record unfolding while preserving `StateEq3` and `coreEnabled`. -/
theorem waveStep_exists {cid : CoreId} (hc3 : cid ≠ 3) {sys : BioSystem}
    {clks : List (BitVec 30)} {c₁ : BioCoreState} {sh₁ : BioSharedState}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (hen : sys.coreEnabled.get cid = true)
    (h : CoreIoExec cid (sys.cores.get cid) sys.shared clks c₁ sh₁ ops pcs)
    (hno3 : ∀ op ∈ ops, ioOpNoFifo3 op) :
    ∃ s' : BioSystem,
      BioSystemSteps (clks.map fun clk => .coreStep cid clk) sys s' ∧
      StateEq3 sys s' ∧
      s'.cores = sys.cores.set cid c₁ ∧
      s'.coreEnabled = sys.coreEnabled ∧
      s'.shared = sh₁ :=
  ⟨_, (coreIoExec_to_waveStep hen h).steps, coreIoExec_stateEq3 hc3 h hno3, rfl, rfl, rfl⟩

theorem pushFifoList_5 (f : BioFifo) (he : f.entries = []) (w0 w1 w2 w3 w4 : BitVec 32) :
    (pushFifoList f [w0, w1, w2, w3, w4]).entries = [w0, w1, w2, w3, w4] := by
  cases f with
  | mk es lr =>
    simp only at he
    subst he
    simp [pushFifoList, BioFifo.push, BioFifo.writable, bioFifoDepth]

theorem feedFifo0_stateEq3 (ws : List (BitVec 32)) (bio : BioSystem) :
    StateEq3 bio (feedFifo0 ws bio) := by
  dsimp only [StateEq3, feedFifo0]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem feedFifo0_coreEnabled (ws : List (BitVec 32)) (bio : BioSystem) :
    (feedFifo0 ws bio).coreEnabled = bio.coreEnabled := rfl

private theorem feedFifo0_cores (ws : List (BitVec 32)) (bio : BioSystem) :
    (feedFifo0 ws bio).cores = bio.cores := rfl

private theorem feedFifo0_imems (ws : List (BitVec 32)) (bio : BioSystem) :
    (feedFifo0 ws bio).shared.imems = bio.shared.imems := rfl

private theorem feedFifo0_fifo0 (ws : List (BitVec 32)) (bio : BioSystem) :
    (feedFifo0 ws bio).shared.fifos.get 0 = pushFifoList (bio.shared.fifos.get 0) ws := rfl

private theorem feedFifo0_fifo1 (ws : List (BitVec 32)) (bio : BioSystem) :
    (feedFifo0 ws bio).shared.fifos.get 1 = bio.shared.fifos.get 1 := rfl

private theorem feedFifo0_fifo2 (ws : List (BitVec 32)) (bio : BioSystem) :
    (feedFifo0 ws bio).shared.fifos.get 2 = bio.shared.fifos.get 2 := rfl

theorem feedLane3Halt_stateEq3 (flags : Lane3 → BitVec 24) (bio : BioSystem) :
    StateEq3 bio (feedLane3Halt flags bio) := by
  dsimp only [StateEq3, feedLane3Halt]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Protocol 1 — `w5_ovl3_c{0,1,2}` + `w5_ovl3_probe` (59/71-Step 3-Core Kahn) -/

/-- Canonical 59-step `.coreStep`-only Kahn broadcast schedule for `w5_ovl3_c{0,1,2}`. -/
def ovl3LoadEvs : List BioEvent :=
  coreRunEvs 0 23 ++ coreRunEvs 1 21 ++ coreRunEvs 2 15

/-- Canonical 71-step `.coreStep`-only Kahn broadcast + dynamic `w5_ovl3_probe` schedule. -/
def ovl3ProbeEvs : List BioEvent :=
  ovl3LoadEvs ++ coreRunEvs 0 4 ++ coreRunEvs 1 4 ++ coreRunEvs 2 4

theorem ovl3LoadEvs_all_crypto : ∀ ev ∈ ovl3LoadEvs, IsCryptoEnvBioEvent ev := by
  intro ev hm
  simp only [ovl3LoadEvs, List.mem_append] at hm
  rcases hm with (h | h) | h <;> exact coreRunEvs_all_crypto _ _ ev h

theorem ovl3ProbeEvs_all_crypto : ∀ ev ∈ ovl3ProbeEvs, IsCryptoEnvBioEvent ev := by
  intro ev hm
  simp only [ovl3ProbeEvs, List.mem_append] at hm
  rcases hm with (((h | h) | h) | h)
  · exact ovl3LoadEvs_all_crypto ev h
  · exact coreRunEvs_all_crypto 0 4 ev h
  · exact coreRunEvs_all_crypto 1 4 ev h
  · exact coreRunEvs_all_crypto 2 4 ev h

private theorem corePcTrace_cons_head (cid : CoreId) (s : BioSystem) (e : List BioEvent) :
    corePcTrace cid s e = (s.cores.get cid).pc :: (corePcTrace cid s e).tail := by
  cases e <;> rfl

private theorem corePcTrace_append (cid : CoreId) {s0 s1 s2 : BioSystem} {e1 e2 : List BioEvent}
    (h1 : BioSystemSteps e1 s0 s1) (h2 : BioSystemSteps e2 s1 s2) :
    corePcTrace cid s0 (e1 ++ e2) = corePcTrace cid s0 e1 ++ (corePcTrace cid s1 e2).tail := by
  induction h1 with
  | nil s =>
    simpa [corePcTrace] using corePcTrace_cons_head cid s e2
  | cons hs _ ih =>
    simp only [List.cons_append, corePcTrace, hs, ih h2]

private theorem corePcTrace_append3 (cid : CoreId) {s0 s1 s2 s3 : BioSystem}
    {e0 e1 e2 : List BioEvent} (h0 : BioSystemSteps e0 s0 s1) (h1 : BioSystemSteps e1 s1 s2)
    (h2 : BioSystemSteps e2 s2 s3) :
    corePcTrace cid s0 (e0 ++ e1 ++ e2) =
      corePcTrace cid s0 e0 ++ (corePcTrace cid s1 e1).tail ++ (corePcTrace cid s2 e2).tail := by
  rw [corePcTrace_append cid (bioSteps_trans h0 h1) h2, corePcTrace_append cid h0 h1]

private theorem replicate_append {α : Type} (m n : Nat) (x : α) :
    List.replicate m x ++ List.replicate n x = List.replicate (m + n) x := by
  induction m with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_add]

private theorem replicate_succ_tail {α : Type} (n : Nat) (x : α) :
    (List.replicate (n + 1) x).tail = List.replicate n x := rfl

private theorem replicate_succ_append_tail {α : Type} (n : Nat) (x : α) (xs : List α) :
    List.replicate (n + 1) x ++ (x :: xs).tail = List.replicate n x ++ (x :: xs) := by
  rw [List.replicate_succ', List.tail_cons, List.append_assoc]
  rfl

/-- **3-Core Kahn Self-DMA Broadcast Loader (`ovl3_kahn_load_exec`, Arbitrary 4-Word Payload):**
Relays `[16, w0, w1, w2, w3]` along `FIFO 0 → C0 → FIFO 1 → C1 → FIFO 2 → C2`, self-overwrites
`IMEM[0..3]` on all 3 cores, jumps all 3 cores to `0x0000`, drains FIFOs `0..2`, preserves
`StateEq3`, and produces an exact payload-independent `corePcTrace` across ALL 4 cores! -/
theorem ovl3_kahn_load_exec (w0 w1 w2 w3 : BitVec 32) (bio0 : BioSystem)
    (hR : Cluster012ResetReady ovl3Img bio0) :
    let s0 := feedFifo0 (ovl3PayloadPacket w0 w1 w2 w3) bio0
    ∃ sL : BioSystem,
      BioSystemSteps ovl3LoadEvs s0 sL ∧
      StateEq3 bio0 sL ∧
      sL.coreEnabled = bio0.coreEnabled ∧
      (∀ c : Lane3,
        (sL.cores.get (laneCoreId c)).pc = 0#32 ∧
        (sL.cores.get (laneCoreId c)).trapped = false ∧
        (sL.cores.get (laneCoreId c)).pendingWb = none ∧
        (sL.shared.fifos.get (laneCoreId c)).entries = [] ∧
        sL.shared.imems.get (laneCoreId c) =
          write4Words (bio0.shared.imems.get (laneCoreId c)) w0 w1 w2 w3) ∧
      (∀ c : CoreId, corePcTrace c s0 ovl3LoadEvs =
        match c with
        | ⟨0, _⟩ => (ovl3C0LoadPcs ++ [0#32]) ++ List.replicate 36 0#32
        | ⟨1, _⟩ => List.replicate 23 0#32 ++ (ovl3C1LoadPcs ++ [0#32]) ++ List.replicate 15 0#32
        | ⟨2, _⟩ => List.replicate 44 0#32 ++ (ovl3C2LoadPcs ++ [0#32])
        | ⟨3, _⟩ => List.replicate 60 (bio0.cores.get 3).pc) := by
  dsimp only
  generalize hs0 : feedFifo0 (ovl3PayloadPacket w0 w1 w2 w3) bio0 = s0
  obtain ⟨hEn, hCore, hFif, _, hIm⟩ := hR
  have hs0En : s0.coreEnabled = bio0.coreEnabled := hs0 ▸ feedFifo0_coreEnabled _ bio0
  have hs0C : s0.cores = bio0.cores := hs0 ▸ feedFifo0_cores _ bio0
  have hs0Im : s0.shared.imems = bio0.shared.imems := hs0 ▸ feedFifo0_imems _ bio0
  have hs0St3 : StateEq3 bio0 s0 := hs0 ▸ feedFifo0_stateEq3 _ bio0
  have hEn0 : s0.coreEnabled.get 0 = true := hs0En ▸ hEn 0
  have hEn1 : s0.coreEnabled.get 1 = true := hs0En ▸ hEn 1
  have hEn2 : s0.coreEnabled.get 2 = true := hs0En ▸ hEn 2
  have hf0 : (s0.shared.fifos.get 0).entries = [16#32, w0, w1, w2, w3] :=
    (hs0 ▸ feedFifo0_fifo0 _ bio0) ▸
      pushFifoList_5 (bio0.shared.fifos.get 0) (hFif 0) 16#32 w0 w1 w2 w3
  have hf1 : (s0.shared.fifos.get 1).entries = [] := (hs0 ▸ feedFifo0_fifo1 _ bio0) ▸ hFif 1
  have hf2 : (s0.shared.fifos.get 2).entries = [] := (hs0 ▸ feedFifo0_fifo2 _ bio0) ▸ hFif 2
  obtain ⟨c0', hIo0, hpc0', hnt0', hnp0'⟩ :=
    w5_ovl3_c0_load_exec (s0.cores.get 0) s0.shared w0 w1 w2 w3 [] (List.replicate 23 0#30)
      (by simp) (hs0C ▸ (hCore 0).2.1) (hs0C ▸ (hCore 0).2.2.1) (hs0C ▸ (hCore 0).1)
      (hs0Im ▸ hIm 0) hf0 (hf1.symm ▸ by decide)
  obtain ⟨s1, hw0, hst01, hcs1, hen1, hsh1⟩ :=
    waveStep_exists (cid := 0) (sys := s0) (by decide) hEn0 hIo0 fun op hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals dsimp only [ioOpNoFifo3]
      all_goals first | trivial | decide
  have hf1_1 : (s1.shared.fifos.get 1).entries = [16#32, w0, w1, w2, w3] := by
    rw [hsh1, Vec4.get_set_same]
    exact pushFifoList_5 (s0.shared.fifos.get 1) hf1 16#32 w0 w1 w2 w3
  have hf0_1 : (s1.shared.fifos.get 0).entries = [] := by
    rw [hsh1, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0), Vec4.get_set_same]
  have hf2_1 : (s1.shared.fifos.get 2).entries = [] := by
    rw [hsh1, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2),
      Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2)]
    exact hf2
  have him1_1 : s1.shared.imems.get 1 = bio0.shared.imems.get 1 := by
    rw [hsh1, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1), hs0Im]
  have him2_1 : s1.shared.imems.get 2 = bio0.shared.imems.get 2 := by
    rw [hsh1, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2), hs0Im]
  have hc1_1 : s1.cores.get 1 = bio0.cores.get 1 := by
    rw [hcs1, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1), hs0C]
  have hc2_1 : s1.cores.get 2 = bio0.cores.get 2 := by
    rw [hcs1, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2), hs0C]
  obtain ⟨c1', hIo1, hpc1', hnt1', hnp1'⟩ :=
    w5_ovl3_c1_load_exec (s1.cores.get 1) s1.shared w0 w1 w2 w3 [] (List.replicate 21 0#30)
      (by simp) (hc1_1 ▸ (hCore 1).2.1) (hc1_1 ▸ (hCore 1).2.2.1) (hc1_1 ▸ (hCore 1).1)
      (him1_1 ▸ hIm 1) hf1_1 (hf2_1.symm ▸ by decide)
  obtain ⟨s2, hw1, hst12, hcs2, hen2, hsh2⟩ :=
    waveStep_exists (cid := 1) (sys := s1) (by decide) (hen1 ▸ hEn1) hIo1 fun op hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals dsimp only [ioOpNoFifo3]
      all_goals decide
  have hf2_2 : (s2.shared.fifos.get 2).entries = [16#32, w0, w1, w2, w3] := by
    rw [hsh2, Vec4.get_set_same]
    exact pushFifoList_5 (s1.shared.fifos.get 2) hf2_1 16#32 w0 w1 w2 w3
  have hf1_2 : (s2.shared.fifos.get 1).entries = [] := by
    rw [hsh2, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1), Vec4.get_set_same]
  have hf0_2 : (s2.shared.fifos.get 0).entries = [] := by
    rw [hsh2, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
      Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0)]
    exact hf0_1
  have him2_2 : s2.shared.imems.get 2 = bio0.shared.imems.get 2 := by
    rw [hsh2, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2), him2_1]
  have hc2_2 : s2.cores.get 2 = bio0.cores.get 2 := by
    rw [hcs2, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2), hc2_1]
  obtain ⟨c2', hIo2, hpc2', hnt2', hnp2'⟩ :=
    w5_ovl3_c2_load_exec (s2.cores.get 2) s2.shared w0 w1 w2 w3 [] (List.replicate 15 0#30)
      (by simp) (hc2_2 ▸ (hCore 2).2.1) (hc2_2 ▸ (hCore 2).2.2.1) (hc2_2 ▸ (hCore 2).1)
      (him2_2 ▸ hIm 2) hf2_2
  obtain ⟨s3, hw2, hst23, hcs3, hen3, hsh3⟩ :=
    waveStep_exists (cid := 2) (sys := s2) (by decide) (hen2 ▸ hen1 ▸ hEn2) hIo2 fun op hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      all_goals dsimp only [ioOpNoFifo3]
      all_goals decide
  have hf2_3 : (s3.shared.fifos.get 2).entries = [] := by
    rw [hsh3, Vec4.get_set_same]
  have hPcTr : ∀ c : CoreId, corePcTrace c s0 ovl3LoadEvs =
      match c with
      | ⟨0, _⟩ => (ovl3C0LoadPcs ++ [0#32]) ++ List.replicate 36 0#32
      | ⟨1, _⟩ => List.replicate 23 0#32 ++ (ovl3C1LoadPcs ++ [0#32]) ++ List.replicate 15 0#32
      | ⟨2, _⟩ => List.replicate 44 0#32 ++ (ovl3C2LoadPcs ++ [0#32])
      | ⟨3, _⟩ => List.replicate 60 (bio0.cores.get 3).pc := by
    intro cid
    simp only [ovl3LoadEvs, coreRunEvs]
    rw [corePcTrace_append3 cid hw0 hw1 hw2]
    rcases coreId_four_cases cid with rfl | rfl | rfl | rfl
    · rw [coreIoExec_corePcTrace_self hEn0 hIo0,
          coreIoExec_corePcTrace_other (by decide) (hen1 ▸ hEn1),
          coreIoExec_corePcTrace_other (by decide) (hen2 ▸ hen1 ▸ hEn2)]
      have hp0_1 : (s1.cores.get 0).pc = 0#32 := by
        rw [hcs1, Vec4.get_set_same]
        exact hpc0'
      have hp0_2 : (s2.cores.get 0).pc = 0#32 := by
        rw [hcs2, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0), hp0_1]
      rw [hpc0', hp0_1, hp0_2]
      simp only [List.length_replicate, replicate_succ_tail]
      rw [List.append_assoc, replicate_append, show 21 + 15 = 36 by decide]
    · rw [coreIoExec_corePcTrace_other (by decide) hEn0,
          coreIoExec_corePcTrace_self (hen1 ▸ hEn1) hIo1,
          coreIoExec_corePcTrace_other (by decide) (hen2 ▸ hen1 ▸ hEn2)]
      have hp1_2 : (s2.cores.get 1).pc = 0#32 := by
        rw [hcs2, Vec4.get_set_same]
        exact hpc1'
      rw [show (s0.cores.get 1).pc = 0#32 from hs0C ▸ (hCore 1).1, hpc1', hp1_2]
      simp only [List.length_replicate, replicate_succ_tail]
      have hhd1 : ovl3C1LoadPcs ++ [0#32] = 0#32 :: (ovl3C1LoadPcs.tail ++ [0#32]) := rfl
      rw [hhd1, replicate_succ_append_tail, ← hhd1]
    · rw [coreIoExec_corePcTrace_other (by decide) hEn0,
          coreIoExec_corePcTrace_other (by decide) (hen1 ▸ hEn1),
          coreIoExec_corePcTrace_self (hen2 ▸ hen1 ▸ hEn2) hIo2]
      rw [show (s0.cores.get 2).pc = 0#32 from hs0C ▸ (hCore 2).1,
          show (s1.cores.get 2).pc = 0#32 from hc2_1 ▸ (hCore 2).1, hpc2']
      simp only [List.length_replicate, replicate_succ_tail]
      have hhd2 : ovl3C2LoadPcs ++ [0#32] = 0#32 :: (ovl3C2LoadPcs.tail ++ [0#32]) := rfl
      rw [replicate_append, show 23 + 1 + 21 = 44 + 1 by decide,
        hhd2, replicate_succ_append_tail, ← hhd2]
    · rw [coreIoExec_corePcTrace_other (by decide) hEn0,
          coreIoExec_corePcTrace_other (by decide) (hen1 ▸ hEn1),
          coreIoExec_corePcTrace_other (by decide) (hen2 ▸ hen1 ▸ hEn2)]
      have h3_0 : (s0.cores.get 3).pc = (bio0.cores.get 3).pc := by
        rw [hs0C]
      have h3_1 : (s1.cores.get 3).pc = (bio0.cores.get 3).pc := by
        rw [← hst01.1, h3_0]
      have h3_2 : (s2.cores.get 3).pc = (bio0.cores.get 3).pc := by
        rw [← hst12.1, h3_1]
      rw [h3_0, h3_1, h3_2]
      simp only [List.length_replicate, replicate_succ_tail]
      rw [replicate_append, replicate_append, show 23 + 1 + 21 + 15 = 60 by decide]
  refine ⟨s3, bioSteps_trans (bioSteps_trans hw0 hw1) hw2,
    (hs0St3.trans hst01).trans (hst12.trans hst23),
    hen3.trans (hen2.trans (hen1.trans hs0En)), fun c => ?_, hPcTr⟩
  rcases lane3_three_cases c with rfl | rfl | rfl
  · have hc0_3 : s3.cores.get 0 = c0' := by
      rw [hcs3, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
        hcs2, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0), hcs1, Vec4.get_set_same]
    refine ⟨hc0_3 ▸ hpc0', hc0_3 ▸ hnt0', hc0_3 ▸ hnp0'.1, ?_, ?_⟩
    · show (s3.shared.fifos.get 0).entries = []
      rw [hsh3, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0)]
      exact hf0_2
    · show s3.shared.imems.get 0 = write4Words (bio0.shared.imems.get 0) w0 w1 w2 w3
      rw [hsh3, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
        hsh2, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0), hsh1, Vec4.get_set_same, hs0Im]
  · have hc1_3 : s3.cores.get 1 = c1' := by
      rw [hcs3, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1), hcs2, Vec4.get_set_same]
    refine ⟨hc1_3 ▸ hpc1', hc1_3 ▸ hnt1', hc1_3 ▸ hnp1'.1, ?_, ?_⟩
    · show (s3.shared.fifos.get 1).entries = []
      rw [hsh3, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1)]
      exact hf1_2
    · show s3.shared.imems.get 1 = write4Words (bio0.shared.imems.get 1) w0 w1 w2 w3
      rw [hsh3, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1),
        hsh2, Vec4.get_set_same, him1_1]
  · have hc2_3 : s3.cores.get 2 = c2' := by
      rw [hcs3, Vec4.get_set_same]
    refine ⟨hc2_3 ▸ hpc2', hc2_3 ▸ hnt2', hc2_3 ▸ hnp2'.1, hf2_3, ?_⟩
    show s3.shared.imems.get 2 = write4Words (bio0.shared.imems.get 2) w0 w1 w2 w3
    rw [hsh3, Vec4.get_set_same, him2_2]

/-- **Complete 71-Step 3-Core Self-DMA Broadcast + Dynamic `w5_ovl3_probe` Execution:**
Dynamically overwrites `IMEM[0..3]` on Cores `0..2` with `w5_ovl3_probe`, jumps to `0x0000`,
executes `w5_ovl3_probe` on all 3 cores, reaches `Ovl3ProbeDone`, and preserves `StateEq3`! -/
theorem ovl3_kahn_probe_exec (bio0 : BioSystem) (hR : Cluster012ResetReady ovl3Img bio0) :
    ∃ sDone : BioSystem,
      BioSystemSteps ovl3ProbeEvs (feedFifo0 ovl3ProbePacket bio0) sDone ∧
      Ovl3ProbeDone sDone ∧
      StateEq3 bio0 sDone := by
  obtain ⟨sL, hL, hStL, hEnEqL, hLaneL, _⟩ := ovl3_kahn_load_exec
    0x000015b7#32 0x80058593#32 0x00a5a023#32 0x00000000#32 bio0 hR
  have hImL : ∀ c : Lane3, ImemMatchesImage (sL.shared.imems.get (laneCoreId c)) w5_ovl3_probe :=
    fun c => (hLaneL c).2.2.2.2 ▸ imemMatchesImage_write4Words_probe _
  have hEnL0 : sL.coreEnabled.get 0 = true := hEnEqL ▸ hR.1 0
  have hEnL1 : sL.coreEnabled.get 1 = true := hEnEqL ▸ hR.1 1
  have hEnL2 : sL.coreEnabled.get 2 = true := hEnEqL ▸ hR.1 2
  obtain ⟨hP0, hImP0⟩ := w5_ovl3_probe_exec 0 (sL.cores.get 0) sL.shared 0#30 0#30 0#30 0#30
    (hLaneL 0).2.1 (hLaneL 0).2.2.1 (hLaneL 0).1 (hImL 0)
  obtain ⟨s1, hw0, hst0, hcs1, hen1, hsh1⟩ :=
    waveStep_exists (sys := sL) (by decide) hEnL0 hP0 fun _ h => nomatch h
  have hc1_1 : s1.cores.get 1 = sL.cores.get 1 := by
    rw [hcs1]
    exact Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1) _
  have him1_1 : s1.shared.imems.get 1 = sL.shared.imems.get 1 := by
    rw [hsh1]
    exact Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1) _
  obtain ⟨hP1, hImP1⟩ := w5_ovl3_probe_exec 1 (s1.cores.get 1) s1.shared 0#30 0#30 0#30 0#30
    (hc1_1 ▸ (hLaneL 1).2.1) (hc1_1 ▸ (hLaneL 1).2.2.1) (hc1_1 ▸ (hLaneL 1).1) (him1_1 ▸ hImL 1)
  obtain ⟨s2, hw1, hst1, hcs2, hen2, hsh2⟩ :=
    waveStep_exists (sys := s1) (by decide) (hen1 ▸ hEnL1) hP1 fun _ h => nomatch h
  have hc2_2 : s2.cores.get 2 = sL.cores.get 2 := by
    rw [hcs2, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2),
      hcs1, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2)]
  have him2_2 : s2.shared.imems.get 2 = sL.shared.imems.get 2 := by
    rw [hsh2, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2),
      hsh1, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2)]
  obtain ⟨hP2, hImP2⟩ := w5_ovl3_probe_exec 2 (s2.cores.get 2) s2.shared 0#30 0#30 0#30 0#30
    (hc2_2 ▸ (hLaneL 2).2.1) (hc2_2 ▸ (hLaneL 2).2.2.1) (hc2_2 ▸ (hLaneL 2).1) (him2_2 ▸ hImL 2)
  obtain ⟨s3, hw2, hst2, hcs3, _, hsh3⟩ :=
    waveStep_exists (sys := s2) (by decide) (hen2 ▸ hen1 ▸ hEnL2) hP2 fun _ h => nomatch h
  refine ⟨s3, bioSteps_trans (bioSteps_trans (bioSteps_trans hL hw0) hw1) hw2, fun c => ?_,
    hStL.trans (hst0.trans (hst1.trans hst2))⟩
  have hF3 : s3.shared.fifos = sL.shared.fifos := by
    rw [hsh3, hsh2, hsh1]
  rcases lane3_three_cases c with rfl | rfl | rfl
  · refine ⟨?_, ?_, hF3 ▸ (hLaneL 0).2.2.2.1, ?_⟩
    · show (s3.cores.get 0).trapped = true
      rw [hcs3, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
        hcs2, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0), hcs1, Vec4.get_set_same]
    · show (s3.cores.get 0).pc = 0x000c#32
      rw [hcs3, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
        hcs2, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0), hcs1, Vec4.get_set_same]
    · show ImemMatchesImage (s3.shared.imems.get 0) w5_ovl3_probe
      rw [hsh3, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
        hsh2, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0), hsh1]
      exact hImP0
  · refine ⟨?_, ?_, hF3 ▸ (hLaneL 1).2.2.2.1, ?_⟩
    · show (s3.cores.get 1).trapped = true
      rw [hcs3, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1), hcs2, Vec4.get_set_same]
    · show (s3.cores.get 1).pc = 0x000c#32
      rw [hcs3, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1), hcs2, Vec4.get_set_same]
    · show ImemMatchesImage (s3.shared.imems.get 1) w5_ovl3_probe
      rw [hsh3, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1), hsh2]
      exact hImP1
  · refine ⟨?_, ?_, hF3 ▸ (hLaneL 2).2.2.2.1, ?_⟩
    · show (s3.cores.get 2).trapped = true
      rw [hcs3, Vec4.get_set_same]
    · show (s3.cores.get 2).pc = 0x000c#32
      rw [hcs3, Vec4.get_set_same]
    · show ImemMatchesImage (s3.shared.imems.get 2) w5_ovl3_probe
      rw [hsh3]
      exact hImP2

/-! ## 3. Protocol 2 — `lane3_v5_c{0,1,2}` (156-Step 3-Core Barrier Halt + Core 3 Disjointness) -/

/-- Canonical 49-step `.coreStep`-only schedule for one complete `lane3_v5` `barrier_3core`. -/
def lane3BarrierEvs : List BioEvent :=
  coreRunEvs 1 2 ++ coreRunEvs 2 5 ++ coreRunEvs 0 7 ++ coreRunEvs 1 5 ++
  coreRunEvs 2 8 ++ coreRunEvs 0 10 ++ coreRunEvs 1 6 ++ coreRunEvs 2 6

/-- Canonical 156-step `.coreStep`-only schedule executing `lane3_v5_c{0,1,2}` from reset to
clean halt trap on all 3 cores. -/
def lane3HaltEvs : List BioEvent :=
  coreRunEvs 0 7 ++ coreRunEvs 1 7 ++ coreRunEvs 2 7 ++
  coreRunEvs 0 5 ++ coreRunEvs 1 1 ++ coreRunEvs 2 1 ++
  lane3BarrierEvs ++
  coreRunEvs 0 6 ++ coreRunEvs 1 6 ++ coreRunEvs 2 6 ++
  lane3BarrierEvs ++
  coreRunEvs 0 4 ++ coreRunEvs 1 4 ++ coreRunEvs 2 4

theorem lane3BarrierEvs_all_crypto : ∀ ev ∈ lane3BarrierEvs, IsCryptoEnvBioEvent ev := by
  intro ev hm
  simp only [lane3BarrierEvs, List.mem_append] at hm
  rcases hm with (((((((h | h) | h) | h) | h) | h) | h) | h) <;>
    exact coreRunEvs_all_crypto _ _ ev h

theorem lane3HaltEvs_all_crypto : ∀ ev ∈ lane3HaltEvs, IsCryptoEnvBioEvent ev := by
  intro ev hm
  simp only [lane3HaltEvs, List.mem_append] at hm
  rcases hm with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    first | exact coreRunEvs_all_crypto _ _ ev h | exact lane3BarrierEvs_all_crypto ev h

/-- Complete 49-step `lane3_v5` `barrier_3core` wave across Cores `0..2`. -/
theorem lane3_barrier_wave (s : BioSystem)
    (hEn : ∀ c : Lane3, s.coreEnabled.get (laneCoreId c) = true)
    (hnt : ∀ c : Lane3, (s.cores.get (laneCoreId c)).trapped = false)
    (hnp : ∀ c : Lane3, (s.cores.get (laneCoreId c)).pendingWb = none)
    (hpc : ∀ c : Lane3, (s.cores.get (laneCoreId c)).pc = (lane3Layout c).barrierPc)
    (hIm : ∀ c : Lane3, ImemMatchesImage (s.shared.imems.get (laneCoreId c)) (lane3Img c)) :
    ∃ s' : BioSystem,
      BioSystemSteps lane3BarrierEvs s s' ∧
      StateEq3 s s' ∧
      s'.coreEnabled = s.coreEnabled ∧
      s'.shared.imems = s.shared.imems ∧
      s'.shared.fifos = s.shared.fifos ∧
      (∀ c : Lane3,
        (s'.cores.get (laneCoreId c)).pc = (s.cores.get (laneCoreId c)).regs.get .ra &&& ~~~1#32 ∧
        (s'.cores.get (laneCoreId c)).trapped = false ∧
        (s'.cores.get (laneCoreId c)).pendingWb = none ∧
        (∀ r, r ≠ .x14 → (s'.cores.get (laneCoreId c)).regs.get r =
          (s.cores.get (laneCoreId c)).regs.get r)) := by
  have hEn0 : s.coreEnabled.get 0 = true := hEn 0
  have hEn1 : s.coreEnabled.get 1 = true := hEn 1
  have hEn2 : s.coreEnabled.get 2 = true := hEn 2
  obtain ⟨r1a, h1a, hr1a⟩ := lane3_barrier_c1_segA (s.cores.get 1) s.shared 0#30 0#30
    (hnt 1) (hnp 1) (hpc 1) (hIm 1)
  obtain ⟨s1, hw1a, hst1, hcs1, hen1, hsh1⟩ :=
    waveStep_exists (sys := s) (by decide) hEn1 h1a fun op h => by
      simp only [List.mem_singleton] at h
      subst h
      trivial
  have hc2_1 : s1.cores.get 2 = s.cores.get 2 := hcs1 ▸ Vec4.get_set_of_ne _ (by decide) _
  have hev0_1 : s1.shared.eventBits.getLsbD 0 = true := by
    rw [hsh1]
    simp
  obtain ⟨r2a, h2a, hr2a⟩ := lane3_barrier_c2_segA (s1.cores.get 2) s1.shared 0#30 0#30 0#30 0#30
    0#30 (hc2_1 ▸ hnt 2) (hc2_1 ▸ hnp 2) (hc2_1 ▸ hpc 2) (hsh1 ▸ hIm 2) hev0_1
  obtain ⟨s2, hw2a, hst2, hcs2, hen2, hsh2⟩ :=
    waveStep_exists (sys := s1) (by decide) (hen1 ▸ hEn2) h2a fun op h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> trivial
  have hc0_2 : s2.cores.get 0 = s.cores.get 0 := by
    rw [hcs2, Vec4.get_set_of_ne _ (by decide), hcs1, Vec4.get_set_of_ne _ (by decide)]
  have hev1_2 : s2.shared.eventBits.getLsbD 1 = true := by
    rw [hsh2]
    simp
  obtain ⟨r0a, h0a, hr0a⟩ := lane3_barrier_c0_segA (s2.cores.get 0) s2.shared 0#30 0#30 0#30 0#30
    0#30 0#30 0#30 (hc0_2 ▸ hnt 0) (hc0_2 ▸ hnp 0) (hc0_2 ▸ hpc 0) (hsh2 ▸ hsh1 ▸ hIm 0) hev1_2
  obtain ⟨s3, hw0a, hst3, hcs3, hen3, hsh3⟩ :=
    waveStep_exists (sys := s2) (by decide) (hen2 ▸ hen1 ▸ hEn0) h0a fun op h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> trivial
  have hc1_3 : s3.cores.get 1 = { s.cores.get 1 with pc := 0x05aa#32, regs := r1a } := by
    rw [hcs3, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1),
      hcs2, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1), hcs1, Vec4.get_set_same]
  have hev2_3 : s3.shared.eventBits.getLsbD 2 = true := by simp [hsh3]
  obtain ⟨r1b, h1b, hr1b⟩ := lane3_barrier_c1_segB (s3.cores.get 1) s3.shared 0#30 0#30 0#30 0#30
    0#30 (hc1_3.symm ▸ hnt 1) (hc1_3.symm ▸ hnp 1) (hc1_3.symm ▸ rfl)
    (hsh3 ▸ hsh2 ▸ hsh1 ▸ hIm 1) hev2_3
  obtain ⟨s4, hw1b, hst4, hcs4, hen4, hsh4⟩ :=
    waveStep_exists (sys := s3) (by decide) (hen3 ▸ hen2 ▸ hen1 ▸ hEn1) h1b fun op h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> trivial
  have hc2_4 : s4.cores.get 2 =
      { s1.cores.get 2 with pc := 0x05b4#32, regs := r2a, eventMask := 1#32 } := by
    rw [hcs4, Vec4.get_set_of_ne _ (by decide), hcs3, Vec4.get_set_of_ne _ (by decide),
      hcs2, Vec4.get_set_same]
  have hev2_4 : s4.shared.eventBits.getLsbD 2 = true := by simp [hsh4, hev2_3]
  have hev3_4 : s4.shared.eventBits.getLsbD 3 = true := by simp [hsh4]
  obtain ⟨r2b, h2b, hr2b⟩ := lane3_barrier_c2_segB (s4.cores.get 2) s4.shared 0#30 0#30 0#30 0#30
    0#30 0#30 0#30 0#30 (hc2_4.symm ▸ hc2_1.symm ▸ hnt 2) (hc2_4.symm ▸ hc2_1.symm ▸ hnp 2)
    (hc2_4.symm ▸ rfl) (hsh4 ▸ hsh3 ▸ hsh2 ▸ hsh1 ▸ hIm 2) hev2_4 hev3_4
  obtain ⟨s5, hw2b, hst5, hcs5, hen5, hsh5⟩ :=
    waveStep_exists (sys := s4) (by decide) (hen4 ▸ hen3 ▸ hen2 ▸ hen1 ▸ hEn2) h2b fun op h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> trivial
  have hc0_5 : s5.cores.get 0 =
      { s2.cores.get 0 with pc := 0x05ce#32, regs := r0a, eventMask := 2#32 } := by
    rw [hcs5, Vec4.get_set_of_ne _ (by decide), hcs4, Vec4.get_set_of_ne _ (by decide),
      hcs3, Vec4.get_set_same]
  have hev4_5 : s5.shared.eventBits.getLsbD 4 = true := by simp [hsh5]
  obtain ⟨r0b, h0b, hr0b⟩ := lane3_barrier_c0_segB (s5.cores.get 0) s5.shared
    (List.replicate 10 0#30) (by simp) (hc0_5.symm ▸ hc0_2.symm ▸ hnt 0)
    (hc0_5.symm ▸ hc0_2.symm ▸ hnp 0) (hc0_5.symm ▸ rfl)
    (hsh5 ▸ hsh4 ▸ hsh3 ▸ hsh2 ▸ hsh1 ▸ hIm 0) hev4_5
  obtain ⟨s6, hw0b, hst6, hcs6, hen6, hsh6⟩ :=
    waveStep_exists (sys := s5) (by decide) (hen5 ▸ hen4 ▸ hen3 ▸ hen2 ▸ hen1 ▸ hEn0) h0b
      fun op h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> trivial
  have hc1_6 : s6.cores.get 1 =
      { s3.cores.get 1 with pc := 0x05b4#32, regs := r1b, eventMask := 4#32 } := by
    rw [hcs6, Vec4.get_set_of_ne _ (by decide), hcs5, Vec4.get_set_of_ne _ (by decide),
      hcs4, Vec4.get_set_same]
  have hev5_6 : s6.shared.eventBits.getLsbD 5 = true := by simp [hsh6]
  obtain ⟨r1c, h1c, hr1c⟩ := lane3_barrier_c1_segC (s6.cores.get 1) s6.shared 0#30 0#30 0#30 0#30
    0#30 0#30 (hc1_6.symm ▸ hc1_3.symm ▸ hnt 1) (hc1_6.symm ▸ hc1_3.symm ▸ hnp 1)
    (hc1_6.symm ▸ rfl) (hsh6 ▸ hsh5 ▸ hsh4 ▸ hsh3 ▸ hsh2 ▸ hsh1 ▸ hIm 1) hev5_6
  obtain ⟨s7, hw1c, hst7, hcs7, hen7, hsh7⟩ :=
    waveStep_exists (sys := s6) (by decide) (hen6 ▸ hen5 ▸ hen4 ▸ hen3 ▸ hen2 ▸ hen1 ▸ hEn1) h1c
      fun op h => by
        simp only [List.mem_singleton] at h
        subst h
        trivial
  have hc2_7 : s7.cores.get 2 =
      { s4.cores.get 2 with pc := 0x05c4#32, regs := r2b, eventMask := 8#32 } := by
    rw [hcs7, Vec4.get_set_of_ne _ (by decide), hcs6, Vec4.get_set_of_ne _ (by decide),
      hcs5, Vec4.get_set_same]
  obtain ⟨r2c, h2c, hr2c⟩ := lane3_barrier_c2_segC (s7.cores.get 2) s7.shared 0#30 0#30 0#30 0#30
    0#30 0#30 (hc2_7.symm ▸ hc2_4.symm ▸ hc2_1.symm ▸ hnt 2)
    (hc2_7.symm ▸ hc2_4.symm ▸ hc2_1.symm ▸ hnp 2) (hc2_7.symm ▸ rfl)
    (hsh7 ▸ hsh6 ▸ hsh5 ▸ hsh4 ▸ hsh3 ▸ hsh2 ▸ hsh1 ▸ hIm 2) (hsh7 ▸ hev5_6)
  obtain ⟨s8, hw2c, hst8, hcs8, hen8, hsh8⟩ :=
    waveStep_exists (sys := s7) (by decide)
      (hen7 ▸ hen6 ▸ hen5 ▸ hen4 ▸ hen3 ▸ hen2 ▸ hen1 ▸ hEn2) h2c fun op h => by
        simp only [List.mem_singleton] at h
        subst h
        trivial
  have hSteps : BioSystemSteps lane3BarrierEvs s s8 :=
    bioSteps_trans (bioSteps_trans (bioSteps_trans (bioSteps_trans (bioSteps_trans (bioSteps_trans
      (bioSteps_trans hw1a hw2a) hw0a) hw1b) hw2b) hw0b) hw1c) hw2c
  have hSt : StateEq3 s s8 :=
    hst1.trans (hst2.trans (hst3.trans (hst4.trans (hst5.trans (hst6.trans (hst7.trans hst8))))))
  have hEnAll : s8.coreEnabled = s.coreEnabled :=
    hen8.trans (hen7.trans (hen6.trans (hen5.trans (hen4.trans (hen3.trans (hen2.trans hen1))))))
  have hImAll : s8.shared.imems = s.shared.imems := by
    rw [hsh8, hsh7, hsh6, hsh5, hsh4, hsh3, hsh2, hsh1]
  have hFifAll : s8.shared.fifos = s.shared.fifos := by
    rw [hsh8, hsh7, hsh6, hsh5, hsh4, hsh3, hsh2, hsh1]
  refine ⟨s8, hSteps, hSt, hEnAll, hImAll, hFifAll, fun c => ?_⟩
  rcases lane3_three_cases c with rfl | rfl | rfl
  · let ra0 := (s5.cores.get 0).regs.get .ra &&& ~~~1#32
    have hc0_8 : s8.cores.get 0 =
        { s5.cores.get 0 with pc := ra0, regs := r0b, eventMask := 58728449#32 } := by
      rw [hcs8, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
        hcs7, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0), hcs6, Vec4.get_set_same]
    have h0r : ∀ r, r ≠ .x14 → (s5.cores.get 0).regs.get r = (s.cores.get 0).regs.get r :=
      fun r hr => hc0_5.symm ▸ (hr0a r hr).trans (hc0_2.symm ▸ rfl)
    refine ⟨hc0_8.symm ▸ h0r .ra (by decide) ▸ rfl, hc0_8.symm ▸ hc0_5.symm ▸ hc0_2.symm ▸ hnt 0,
      hc0_8.symm ▸ hc0_5.symm ▸ hc0_2.symm ▸ hnp 0,
      fun r hr => hc0_8.symm ▸ (hr0b r hr).trans (h0r r hr)⟩
  · let ra1 := (s6.cores.get 1).regs.get .ra &&& ~~~1#32
    have hc1_8 : s8.cores.get 1 =
        { s6.cores.get 1 with pc := ra1, regs := r1c, eventMask := 58728449#32 } := by
      rw [hcs8, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1), hcs7, Vec4.get_set_same]
    have h1r : ∀ r, r ≠ .x14 → (s6.cores.get 1).regs.get r = (s.cores.get 1).regs.get r :=
      fun r hr => hc1_6.symm ▸ (hr1b r hr).trans (hc1_3.symm ▸ hr1a r hr)
    refine ⟨hc1_8.symm ▸ h1r .ra (by decide) ▸ rfl, hc1_8.symm ▸ hc1_6.symm ▸ hc1_3.symm ▸ hnt 1,
      hc1_8.symm ▸ hc1_6.symm ▸ hc1_3.symm ▸ hnp 1,
      fun r hr => hc1_8.symm ▸ (hr1c r hr).trans (h1r r hr)⟩
  · let ra2 := (s7.cores.get 2).regs.get .ra &&& ~~~1#32
    have hc2_8 : s8.cores.get 2 =
        { s7.cores.get 2 with pc := ra2, regs := r2c, eventMask := 58728449#32 } :=
      hcs8 ▸ Vec4.get_set_same _ _ _
    have h2r : ∀ r, r ≠ .x14 → (s7.cores.get 2).regs.get r = (s.cores.get 2).regs.get r :=
      fun r hr => hc2_7.symm ▸ (hr2b r hr).trans (hc2_4.symm ▸ (hr2a r hr).trans (hc2_1.symm ▸ rfl))
    refine ⟨hc2_8.symm ▸ h2r .ra (by decide) ▸ rfl,
      hc2_8.symm ▸ hc2_7.symm ▸ hc2_4.symm ▸ hc2_1.symm ▸ hnt 2,
      hc2_8.symm ▸ hc2_7.symm ▸ hc2_4.symm ▸ hc2_1.symm ▸ hnp 2,
      fun r hr => hc2_8.symm ▸ (hr2c r hr).trans (h2r r hr)⟩

/-- **3-Core Barrier-Synchronized `lane3_v5_c{0,1,2}` Halt Execution (`lane3_kahn_halt_exec`):**
For ANY arbitrary secret 24-bit flag triple `flags : Lane3 → BitVec 24`, executes all 156
`.coreStep` events from `feedLane3Halt flags bio0` to `Lane3HaltDone`, preserving `StateEq3`! -/
theorem lane3_kahn_halt_exec (flags : Lane3 → BitVec 24) (bio0 : BioSystem)
    (hR : Cluster012ResetReady lane3Img bio0) :
    ∃ sDone : BioSystem,
      BioSystemSteps lane3HaltEvs (feedLane3Halt flags bio0) sDone ∧
      Lane3HaltDone sDone ∧
      StateEq3 bio0 sDone := by
  let s0 := feedLane3Halt flags bio0
  obtain ⟨hEn, hCore, hFif, _, hIm⟩ := hR
  have hEn0 : s0.coreEnabled.get 0 = true := hEn 0
  have hEn1 : s0.coreEnabled.get 1 = true := hEn 1
  have hEn2 : s0.coreEnabled.get 2 = true := hEn 2
  have hF0 : ∀ c : Lane3, (s0.shared.fifos.get (laneCoreId c)).entries =
      [lane3HaltWord (flags c)] := fun c => by
    have hpu : ∀ (f : BioFifo) (w : BitVec 32), f.entries = [] → (f.push w).entries = [w] :=
      fun f w hf => by
        cases f with
        | mk es lr =>
          simp only at hf
          subst hf
          simp [BioFifo.push, BioFifo.writable, bioFifoDepth]
    rcases lane3_three_cases c with rfl | rfl | rfl
    · exact hpu _ _ (hFif 0)
    · exact hpu _ _ (hFif 1)
    · exact hpu _ _ (hFif 2)
  have hev6 : s0.shared.eventBits.getLsbD 6 = true := by
    simp [s0, feedLane3Halt]
  have hS0 := lane3_start_exec 0 (s0.cores.get 0) s0.shared (List.replicate 7 0#30) (by simp)
    (hCore 0).2.1 (hCore 0).2.2.1 (hCore 0).1 (hIm 0)
  obtain ⟨s1, hwS0, hst01, hcs1, hen1, hsh1⟩ :=
    waveStep_exists (cid := 0) (sys := s0) (by decide) hEn0 hS0 fun _ h => nomatch h
  have hc1_1 : s1.cores.get 1 = bio0.cores.get 1 :=
    hcs1 ▸ Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1) _
  have hS1 := lane3_start_exec 1 (s1.cores.get 1) s1.shared (List.replicate 7 0#30) (by simp)
    (hc1_1 ▸ (hCore 1).2.1) (hc1_1 ▸ (hCore 1).2.2.1) (hc1_1 ▸ (hCore 1).1) (hsh1 ▸ hIm 1)
  obtain ⟨s2, hwS1, hst12, hcs2, hen2, hsh2⟩ :=
    waveStep_exists (cid := 1) (sys := s1) (by decide) (hen1 ▸ hEn1) hS1 fun _ h => nomatch h
  have hc2_2 : s2.cores.get 2 = bio0.cores.get 2 := by
    rw [hcs2, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2),
      hcs1, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2)]
    rfl
  have hS2 := lane3_start_exec 2 (s2.cores.get 2) s2.shared (List.replicate 7 0#30) (by simp)
    (hc2_2 ▸ (hCore 2).2.1) (hc2_2 ▸ (hCore 2).2.2.1) (hc2_2 ▸ (hCore 2).1) (hsh2 ▸ hsh1 ▸ hIm 2)
  obtain ⟨s3, hwS2, hst23, hcs3, hen3, hsh3⟩ :=
    waveStep_exists (cid := 2) (sys := s2) (by decide) (hen2 ▸ hen1 ▸ hEn2) hS2 fun _ h => nomatch h
  let c0_3 : BioCoreState :=
    { s0.cores.get 0 with
      pc := 0x01d4#32, regs := (s0.cores.get 0).regs.set .sp 0x0bc8#32,
      gpioMask := 8380417#32, eventMask := 58728449#32 }
  have hc0_3 : s3.cores.get 0 = c0_3 := by
    rw [hcs3, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
      hcs2, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0),
      hcs1, Vec4.get_set_same]
  have hW0 := lane3_c0_wait_ev6_exec (s3.cores.get 0) s3.shared 0#30 0#30 0#30 0#30 0#30
    (hc0_3.symm ▸ (hCore 0).2.1) (hc0_3.symm ▸ (hCore 0).2.2.1) (hc0_3.symm ▸ rfl)
    (hsh3 ▸ hsh2 ▸ hsh1 ▸ hIm 0) (hsh3 ▸ hsh2 ▸ hsh1 ▸ hev6)
  obtain ⟨s4, hwW0, hst34, hcs4, hen4, hsh4⟩ :=
    waveStep_exists (cid := 0) (sys := s3) (by decide) (hen3 ▸ hen2 ▸ hen1 ▸ hEn0) hW0
      fun op h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> trivial
  let c1_4 : BioCoreState :=
    { s1.cores.get 1 with
      pc := 0x01d4#32, regs := (s1.cores.get 1).regs.set .sp 0x0bc8#32,
      gpioMask := 8380417#32, eventMask := 58728449#32 }
  have hc1_4 : s4.cores.get 1 = c1_4 := by
    rw [hcs4, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1),
      hcs3, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1), hcs2, Vec4.get_set_same]
  have hc1_4_nt : c1_4.trapped = false := (congrArg BioCoreState.trapped hc1_1).trans (hCore 1).2.1
  have hc1_4_np : c1_4.pendingWb = none :=
    (congrArg BioCoreState.pendingWb hc1_1).trans (hCore 1).2.2.1
  have hW1 := lane3_c12_call_barrier_exec 1 (by decide) (s4.cores.get 1) s4.shared 0#30
    (hc1_4.symm ▸ hc1_4_nt) (hc1_4.symm ▸ hc1_4_np)
    (hc1_4.symm ▸ rfl) (hsh4 ▸ hsh3 ▸ hsh2 ▸ hsh1 ▸ hIm 1)
  obtain ⟨s5, hwW1, hst45, hcs5, hen5, hsh5⟩ :=
    waveStep_exists (cid := 1) (sys := s4) (by decide) (hen4 ▸ hen3 ▸ hen2 ▸ hen1 ▸ hEn1) hW1
      fun _ h => nomatch h
  let c2_5 : BioCoreState :=
    { s2.cores.get 2 with
      pc := 0x01d4#32, regs := (s2.cores.get 2).regs.set .sp 0x0bc8#32,
      gpioMask := 8380417#32, eventMask := 58728449#32 }
  have hc2_5 : s5.cores.get 2 = c2_5 := by
    rw [hcs5, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2),
      hcs4, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2), hcs3, Vec4.get_set_same]
  have hc2_5_nt : c2_5.trapped = false := (congrArg BioCoreState.trapped hc2_2).trans (hCore 2).2.1
  have hc2_5_np : c2_5.pendingWb = none :=
    (congrArg BioCoreState.pendingWb hc2_2).trans (hCore 2).2.2.1
  have hW2 := lane3_c12_call_barrier_exec 2 (by decide) (s5.cores.get 2) s5.shared 0#30
    (hc2_5.symm ▸ hc2_5_nt) (hc2_5.symm ▸ hc2_5_np)
    (hc2_5.symm ▸ rfl) (hsh5 ▸ hsh4 ▸ hsh3 ▸ hsh2 ▸ hsh1 ▸ hIm 2)
  obtain ⟨s6, hwW2, hst56, hcs6, hen6, hsh6⟩ :=
    waveStep_exists (cid := 2) (sys := s5) (by decide) (hen5 ▸ hen4 ▸ hen3 ▸ hen2 ▸ hen1 ▸ hEn2) hW2
      fun _ h => nomatch h
  have hEn6 : s6.coreEnabled = bio0.coreEnabled :=
    hen6.trans (hen5.trans (hen4.trans (hen3.trans (hen2.trans hen1))))
  have hIm6 : ∀ c : Lane3, ImemMatchesImage (s6.shared.imems.get (laneCoreId c)) (lane3Img c) :=
    fun c => hsh6 ▸ hsh5 ▸ hsh4 ▸ hsh3 ▸ hsh2 ▸ hsh1 ▸ hIm c
  have hF6 : ∀ c : Lane3, (s6.shared.fifos.get (laneCoreId c)).entries =
      [lane3HaltWord (flags c)] := fun c => hsh6 ▸ hsh5 ▸ hsh4 ▸ hsh3 ▸ hsh2 ▸ hsh1 ▸ hF0 c
  let r0Ev := (((s3.cores.get 0).regs.set .x14 64#32).set .x15 s3.shared.aggregatedEvents).set
    .ra 0x01e2#32
  have hc0_6 : s6.cores.get 0 =
      { s3.cores.get 0 with pc := 0x05bc#32, regs := r0Ev, eventMask := 64#32 } := by
    rw [hcs6, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
      hcs5, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0), hcs4, Vec4.get_set_same]
  let r1Ra := (s4.cores.get 1).regs.set .ra 0x01d6#32
  have hc1_6 : s6.cores.get 1 =
      { s4.cores.get 1 with pc := (lane3Layout 1).barrierPc, regs := r1Ra } := by
    rw [hcs6, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1), hcs5, Vec4.get_set_same]
  let r2Ra := (s5.cores.get 2).regs.set .ra 0x01d6#32
  have hc2_6 : s6.cores.get 2 =
      { s5.cores.get 2 with pc := (lane3Layout 2).barrierPc, regs := r2Ra } := by
    rw [hcs6, Vec4.get_set_same]
  obtain ⟨s7, hB1, hst67, hEn7, hImEq7, hFifEq7, hC7⟩ := lane3_barrier_wave s6
    (fun c => hEn6 ▸ hEn c)
    (fun c => by
      rcases lane3_three_cases c with rfl | rfl | rfl
      · exact hc0_6.symm ▸ hc0_3.symm ▸ (hCore 0).2.1
      · exact hc1_6.symm ▸ hc1_4.symm ▸ hc1_4_nt
      · exact hc2_6.symm ▸ hc2_5.symm ▸ hc2_5_nt)
    (fun c => by
      rcases lane3_three_cases c with rfl | rfl | rfl
      · exact hc0_6.symm ▸ hc0_3.symm ▸ (hCore 0).2.2.1
      · exact hc1_6.symm ▸ hc1_4.symm ▸ hc1_4_np
      · exact hc2_6.symm ▸ hc2_5.symm ▸ hc2_5_np)
    (fun c => by
      rcases lane3_three_cases c with rfl | rfl | rfl
      · exact hc0_6.symm ▸ rfl
      · exact hc1_6.symm ▸ rfl
      · exact hc2_6.symm ▸ rfl)
    hIm6
  have hsp7 : ∀ c : Lane3, (s7.cores.get (laneCoreId c)).regs.get .sp = 0x0bc8#32 := fun c => by
    rw [(hC7 c).2.2.2 .sp (by decide)]
    rcases lane3_three_cases c with rfl | rfl | rfl
    · show (s6.cores.get 0).regs.get .sp = 0x0bc8#32
      rw [hc0_6]
      dsimp only [r0Ev]
      rw [BioRegs.get_set_of_ne _ (by decide), BioRegs.get_set_of_ne _ (by decide),
        BioRegs.get_set_of_ne _ (by decide), hc0_3]
      cases (s0.cores.get 0).regs
      rfl
    · show (s6.cores.get 1).regs.get .sp = 0x0bc8#32
      rw [hc1_6]
      dsimp only [r1Ra]
      rw [BioRegs.get_set_of_ne _ (by decide), hc1_4]
      cases (s1.cores.get 1).regs
      rfl
    · show (s6.cores.get 2).regs.get .sp = 0x0bc8#32
      rw [hc2_6]
      dsimp only [r2Ra]
      rw [BioRegs.get_set_of_ne _ (by decide), hc2_5]
      cases (s2.cores.get 2).regs
      rfl
  have hpc7 : ∀ c : Lane3, (s7.cores.get (laneCoreId c)).pc =
      match c with | ⟨0, _⟩ => 0x01e2#32 | _ => 0x01d6#32 := fun c => by
    rw [(hC7 c).1]
    rcases lane3_three_cases c with rfl | rfl | rfl
    · show (s6.cores.get 0).regs.get .ra &&& ~~~1#32 = 0x01e2#32
      rw [hc0_6]
      dsimp only [r0Ev]
      rw [show (((s3.cores.get 0).regs.set .x14 64#32).set .x15 s3.shared.aggregatedEvents |>.set
        .ra 0x01e2#32).get .ra = 0x01e2#32 from by cases (s3.cores.get 0).regs <;> rfl]
      decide
    · show (s6.cores.get 1).regs.get .ra &&& ~~~1#32 = 0x01d6#32
      rw [hc1_6]
      dsimp only [r1Ra]
      rw [show ((s4.cores.get 1).regs.set .ra 0x01d6#32).get .ra = 0x01d6#32 from by
        cases (s4.cores.get 1).regs <;> rfl]
      decide
    · show (s6.cores.get 2).regs.get .ra &&& ~~~1#32 = 0x01d6#32
      rw [hc2_6]
      dsimp only [r2Ra]
      rw [show ((s5.cores.get 2).regs.set .ra 0x01d6#32).get .ra = 0x01d6#32 from by
        cases (s5.cores.get 2).regs <;> rfl]
      decide
  have hIm7 : ∀ c : Lane3, ImemMatchesImage (s7.shared.imems.get (laneCoreId c)) (lane3Img c) :=
    fun c => hImEq7 ▸ hIm6 c
  have hF7 : ∀ c : Lane3, (s7.shared.fifos.get (laneCoreId c)).entries =
      [lane3HaltWord (flags c)] := fun c => hFifEq7 ▸ hF6 c
  obtain ⟨c0p, hP0, hpc0p, hnt0p, hnp0p, hsp0p, hra0p, hIm0p⟩ :=
    lane3_pop_unpack_exec 0 (s7.cores.get 0) s7.shared (flags 0) [] (List.replicate 6 0#30)
      (by simp) (hC7 0).2.1 (hC7 0).2.2.1 (hpc7 0) (hsp7 0) (hIm7 0) (hF7 0)
  obtain ⟨s8, hwP0, hst78, hcs8, hen8, hsh8⟩ :=
    waveStep_exists (cid := 0) (sys := s7) (by decide) (hEn7 ▸ hEn6 ▸ hEn0) hP0 fun op h => by
      simp only [List.mem_singleton] at h
      subst h
      dsimp only [ioOpNoFifo3]
      decide
  change s8.shared = { s7.shared with
    fifos := s7.shared.fifos.set 0 (s7.shared.fifos.get 0).pop.2
    imems := s7.shared.imems.set 0
      (((s7.shared.imems.get 0).writeWord 756#10 255#32).writeWord 755#10
        ((flags 0).zeroExtend 32)) } at hsh8
  have hc1_8 : s8.cores.get 1 = s7.cores.get 1 :=
    hcs8 ▸ Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1) _
  have him1_8 : s8.shared.imems.get 1 = s7.shared.imems.get 1 :=
    hsh8 ▸ Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1) _
  have hf1_8 : s8.shared.fifos.get 1 = s7.shared.fifos.get 1 :=
    hsh8 ▸ Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1) _
  obtain ⟨c1p, hP1, hpc1p, hnt1p, hnp1p, hsp1p, hra1p, hIm1p⟩ :=
    lane3_pop_unpack_exec 1 (s8.cores.get 1) s8.shared (flags 1) [] (List.replicate 6 0#30)
      (by simp) (hc1_8 ▸ (hC7 1).2.1) (hc1_8 ▸ (hC7 1).2.2.1) (hc1_8 ▸ hpc7 1) (hc1_8 ▸ hsp7 1)
      (him1_8 ▸ hIm7 1) (hf1_8 ▸ hF7 1)
  obtain ⟨s9, hwP1, hst89, hcs9, hen9, hsh9⟩ :=
    waveStep_exists (cid := 1) (sys := s8) (by decide) (hen8 ▸ hEn7 ▸ hEn6 ▸ hEn1) hP1
      fun op h => by
      simp only [List.mem_singleton] at h
      subst h
      dsimp only [ioOpNoFifo3]
      decide
  change s9.shared = { s8.shared with
    fifos := s8.shared.fifos.set 1 (s8.shared.fifos.get 1).pop.2
    imems := s8.shared.imems.set 1
      (((s8.shared.imems.get 1).writeWord 756#10 255#32).writeWord 755#10
        ((flags 1).zeroExtend 32)) } at hsh9
  have hc2_9 : s9.cores.get 2 = s7.cores.get 2 := by
    rw [hcs9, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2),
      hcs8, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2)]
  have him2_9 : s9.shared.imems.get 2 = s7.shared.imems.get 2 := by
    rw [hsh9, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2),
      hsh8, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2)]
  have hf2_9 : s9.shared.fifos.get 2 = s7.shared.fifos.get 2 := by
    rw [hsh9, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2),
      hsh8, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2)]
  obtain ⟨c2p, hP2, hpc2p, hnt2p, hnp2p, hsp2p, hra2p, hIm2p⟩ :=
    lane3_pop_unpack_exec 2 (s9.cores.get 2) s9.shared (flags 2) [] (List.replicate 6 0#30)
      (by simp) (hc2_9 ▸ (hC7 2).2.1) (hc2_9 ▸ (hC7 2).2.2.1) (hc2_9 ▸ hpc7 2) (hc2_9 ▸ hsp7 2)
      (him2_9 ▸ hIm7 2) (hf2_9 ▸ hF7 2)
  obtain ⟨s10, hwP2, hst910, hcs10, hen10, hsh10⟩ :=
    waveStep_exists (cid := 2) (sys := s9) (by decide) (hen9 ▸ hen8 ▸ hEn7 ▸ hEn6 ▸ hEn2) hP2
      fun op h => by
        simp only [List.mem_singleton] at h
        subst h
        dsimp only [ioOpNoFifo3]
        decide
  change s10.shared = { s9.shared with
    fifos := s9.shared.fifos.set 2 (s9.shared.fifos.get 2).pop.2
    imems := s9.shared.imems.set 2
      (((s9.shared.imems.get 2).writeWord 756#10 255#32).writeWord 755#10
        ((flags 2).zeroExtend 32)) } at hsh10
  have hEn10 : s10.coreEnabled = bio0.coreEnabled :=
    hen10.trans (hen9.trans (hen8.trans (hEn7.trans hEn6)))
  have hc0_10 : s10.cores.get 0 = c0p := by
    rw [hcs10, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
      hcs9, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0), hcs8, Vec4.get_set_same]
  have hc1_10 : s10.cores.get 1 = c1p := by
    rw [hcs10, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1), hcs9, Vec4.get_set_same]
  have hc2_10 : s10.cores.get 2 = c2p := hcs10 ▸ Vec4.get_set_same _ _ _
  have hIm10 : ∀ c : Lane3, ImemMatchesImage (s10.shared.imems.get (laneCoreId c)) (lane3Img c) :=
    fun c => by
      rcases lane3_three_cases c with rfl | rfl | rfl
      · show ImemMatchesImage (s10.shared.imems.get 0) (lane3Img 0)
        rw [hsh10, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
          hsh9, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0), hsh8]
        exact hIm0p
      · show ImemMatchesImage (s10.shared.imems.get 1) (lane3Img 1)
        rw [hsh10, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1), hsh9]
        exact hIm1p
      · show ImemMatchesImage (s10.shared.imems.get 2) (lane3Img 2)
        rw [hsh10]
        exact hIm2p
  have hOp10 : ∀ c : Lane3, (s10.shared.imems.get (laneCoreId c)).readWord 756#10 = 255#32 :=
    fun c => by
      have hwr : ∀ (im : Imem) (v : BitVec 32),
          ((im.writeWord 756#10 255#32).writeWord 755#10 v).readWord 756#10 = 255#32 :=
        fun im v => by
          rw [WordMem.readWord_writeWord_ne _ (by decide)]
          unfold WordMem.readWord WordMem.writeWord
          simp
      rcases lane3_three_cases c with rfl | rfl | rfl
      · show (s10.shared.imems.get 0).readWord 756#10 = 255#32
        rw [hsh10, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
          hsh9, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0), hsh8, Vec4.get_set_same]
        exact hwr _ _
      · show (s10.shared.imems.get 1).readWord 756#10 = 255#32
        rw [hsh10, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1), hsh9, Vec4.get_set_same]
        exact hwr _ _
      · show (s10.shared.imems.get 2).readWord 756#10 = 255#32
        rw [hsh10, Vec4.get_set_same]
        exact hwr _ _
  have hF10 : ∀ c : Lane3, (s10.shared.fifos.get (laneCoreId c)).entries = [] := fun c => by
    have hpop1 : ∀ (f : BioFifo) (w : BitVec 32), f.entries = [w] → f.pop.2.entries = [] :=
      fun f w hf => by
        cases f with
        | mk es lr =>
          simp only at hf
          simp [BioFifo.pop, hf]
    rcases lane3_three_cases c with rfl | rfl | rfl
    · show (s10.shared.fifos.get 0).entries = []
      rw [hsh10, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
        hsh9, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0), hsh8, Vec4.get_set_same]
      exact hpop1 _ _ (hF7 0)
    · show (s10.shared.fifos.get 1).entries = []
      rw [hsh10, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1), hsh9, Vec4.get_set_same]
      exact hpop1 _ _ (hf1_8 ▸ hF7 1)
    · show (s10.shared.fifos.get 2).entries = []
      rw [hsh10, Vec4.get_set_same]
      exact hpop1 _ _ (hf2_9 ▸ hF7 2)
  obtain ⟨s11, hB2, hst1011, hEn11, hImEq11, hFifEq11, hC11⟩ := lane3_barrier_wave s10
    (fun c => hEn10 ▸ hEn c)
    (fun c => by
      rcases lane3_three_cases c with rfl | rfl | rfl
      · exact hc0_10 ▸ hnt0p
      · exact hc1_10 ▸ hnt1p
      · exact hc2_10 ▸ hnt2p)
    (fun c => by
      rcases lane3_three_cases c with rfl | rfl | rfl
      · exact hc0_10 ▸ hnp0p
      · exact hc1_10 ▸ hnp1p
      · exact hc2_10 ▸ hnp2p)
    (fun c => by
      rcases lane3_three_cases c with rfl | rfl | rfl
      · exact hc0_10 ▸ hpc0p
      · exact hc1_10 ▸ hpc1p
      · exact hc2_10 ▸ hpc2p)
    hIm10
  have hsp11 : ∀ c : Lane3, (s11.cores.get (laneCoreId c)).regs.get .sp = 0x0bc8#32 := fun c => by
    rw [(hC11 c).2.2.2 .sp (by decide)]
    rcases lane3_three_cases c with rfl | rfl | rfl
    · exact hc0_10 ▸ hsp0p
    · exact hc1_10 ▸ hsp1p
    · exact hc2_10 ▸ hsp2p
  have hpc11 : ∀ c : Lane3, (s11.cores.get (laneCoreId c)).pc = lane3PopRetPc c := fun c => by
    rw [(hC11 c).1]
    rcases lane3_three_cases c with rfl | rfl | rfl
    · show (s10.cores.get 0).regs.get .ra &&& ~~~1#32 = lane3PopRetPc 0
      rw [hc0_10, hra0p]
      decide
    · show (s10.cores.get 1).regs.get .ra &&& ~~~1#32 = lane3PopRetPc 1
      rw [hc1_10, hra1p]
      decide
    · show (s10.cores.get 2).regs.get .ra &&& ~~~1#32 = lane3PopRetPc 2
      rw [hc2_10, hra2p]
      decide
  have hIm11 : ∀ c : Lane3, ImemMatchesImage (s11.shared.imems.get (laneCoreId c)) (lane3Img c) :=
    fun c => hImEq11 ▸ hIm10 c
  have hOp11 : ∀ c : Lane3, (s11.shared.imems.get (laneCoreId c)).readWord 756#10 = 255#32 :=
    fun c => hImEq11 ▸ hOp10 c
  obtain ⟨c0h, hH0, hpc0h, htr0h⟩ := lane3_halt_tail_exec 0 (s11.cores.get 0) s11.shared
    0#30 0#30 0#30 0#30 (hC11 0).2.1 (hC11 0).2.2.1 (hpc11 0) (hsp11 0) (hOp11 0) (hIm11 0)
  obtain ⟨s12, hwH0, hst1112, hcs12, hen12, hsh12⟩ :=
    waveStep_exists (cid := 0) (sys := s11) (by decide) (hEn11 ▸ hEn10 ▸ hEn0) hH0
      fun _ h => nomatch h
  have hc1_12 : s12.cores.get 1 = s11.cores.get 1 :=
    hcs12 ▸ Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1) _
  obtain ⟨c1h, hH1, hpc1h, htr1h⟩ := lane3_halt_tail_exec 1 (s12.cores.get 1) s12.shared
    0#30 0#30 0#30 0#30 (hc1_12 ▸ (hC11 1).2.1) (hc1_12 ▸ (hC11 1).2.2.1) (hc1_12 ▸ hpc11 1)
    (hc1_12 ▸ hsp11 1) (hsh12 ▸ hOp11 1) (hsh12 ▸ hIm11 1)
  obtain ⟨s13, hwH1, hst1213, hcs13, hen13, hsh13⟩ :=
    waveStep_exists (cid := 1) (sys := s12) (by decide) (hen12 ▸ hEn11 ▸ hEn10 ▸ hEn1) hH1
      fun _ h => nomatch h
  have hc2_13 : s13.cores.get 2 = s11.cores.get 2 := by
    rw [hcs13, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2),
      hcs12, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2)]
  obtain ⟨c2h, hH2, hpc2h, htr2h⟩ := lane3_halt_tail_exec 2 (s13.cores.get 2) s13.shared
    0#30 0#30 0#30 0#30 (hc2_13 ▸ (hC11 2).2.1) (hc2_13 ▸ (hC11 2).2.2.1) (hc2_13 ▸ hpc11 2)
    (hc2_13 ▸ hsp11 2) (hsh13 ▸ hsh12 ▸ hOp11 2) (hsh13 ▸ hsh12 ▸ hIm11 2)
  obtain ⟨s14, hwH2, hst1314, hcs14, _, hsh14⟩ :=
    waveStep_exists (cid := 2) (sys := s13) (by decide) (hen13 ▸ hen12 ▸ hEn11 ▸ hEn10 ▸ hEn2) hH2
      fun _ h => nomatch h
  have hSteps : BioSystemSteps lane3HaltEvs s0 s14 :=
    bioSteps_trans (bioSteps_trans (bioSteps_trans (bioSteps_trans (bioSteps_trans (bioSteps_trans
      (bioSteps_trans (bioSteps_trans (bioSteps_trans (bioSteps_trans (bioSteps_trans
        (bioSteps_trans (bioSteps_trans hwS0 hwS1) hwS2) hwW0) hwW1) hwW2) hB1) hwP0) hwP1) hwP2)
      hB2) hwH0) hwH1) hwH2
  have hStAll : StateEq3 bio0 s14 :=
    (feedLane3Halt_stateEq3 flags bio0).trans (hst01.trans (hst12.trans (hst23.trans
      (hst34.trans (hst45.trans (hst56.trans (hst67.trans (hst78.trans (hst89.trans
        (hst910.trans (hst1011.trans (hst1112.trans (hst1213.trans hst1314)))))))))))))
  have hSh14 : s14.shared = s11.shared := hsh14.trans (hsh13.trans hsh12)
  refine ⟨s14, hSteps, fun c => ?_, hStAll⟩
  rcases lane3_three_cases c with rfl | rfl | rfl
  · have hc : s14.cores.get 0 = c0h := by
      rw [hcs14, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
        hcs13, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0), hcs12, Vec4.get_set_same]
    exact ⟨hc ▸ htr0h, hc ▸ hpc0h, hSh14 ▸ hFifEq11 ▸ hF10 0, hSh14 ▸ hIm11 0⟩
  · have hc : s14.cores.get 1 = c1h := by
      rw [hcs14, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1), hcs13, Vec4.get_set_same]
    exact ⟨hc ▸ htr1h, hc ▸ hpc1h, hSh14 ▸ hFifEq11 ▸ hF10 1, hSh14 ▸ hIm11 1⟩
  · have hc : s14.cores.get 2 = c2h := hcs14 ▸ Vec4.get_set_same _ _ _
    exact ⟨hc ▸ htr2h, hc ▸ hpc2h, hSh14 ▸ hFifEq11 ▸ hF10 2, hSh14 ▸ hIm11 2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
