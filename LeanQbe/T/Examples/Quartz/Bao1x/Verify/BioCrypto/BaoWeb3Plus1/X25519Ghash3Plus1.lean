/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.X25519Cluster012
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.GhashCluster3
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam

/-!
# End-to-End BaoWeb `3+1` Concurrent Composition: `X25519_3Bio ⊗ Ghash`
(`BaoWeb3Plus1.X25519Ghash3Plus1`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32 (PicoRv32State)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Concrete BaoWeb `3+1` DMA-Mailbox Spec (`X25519_3Bio ⊗ Ghash`) -/

noncomputable def x25519GhashSpec (kW uW : List (BitVec 32))
    (task3 : GhashCore3Task) (initTagY : GhashBlock) : DmaThreePlusOneSpec true where
  Ev012Ok := isCore012Step
  Ev3Ok := isCore3Step
  Inv012 := X25519DmaInv012 kW uW
  Inv3 := GhashDmaInv3 task3 initTagY
  ev012_sub := isCore012Step_to_dmaEvent012 true
  ev3_sub := isCore3Step_to_dmaEvent3
  inv012_eq := fun _ _ h012 h => x25519DmaInv012_eq012 h012 h
  inv3_eq := fun _ _ h3 h => ghashDmaInv3_eq3 h3 h
  inv012_confined := fun _ h cid hc3 =>
    ⟨(x25519_dma012_confined h cid hc3).1, fun _ => (x25519_dma012_confined h cid hc3).2⟩
  inv3_confined := fun _ h =>
    ⟨(ghash_dma3_confined h).1, fun _ => (ghash_dma3_confined h).2⟩
  inv012_step := fun _ _ h hev _ => x25519_dma012_step_preserves h hev
  inv3_step := fun _ _ h hev => ghash_dma3_step_preserves h hev

def IsX25519GhashEvent (ev : BioEvent) : Prop :=
  isCore012Step ev ∨ isCore3Step ev ∨ isEventNeutral ev = true

private theorem feedX25519Inputs_dmaStateEq3 (inp : List (BitVec 32) × List (BitVec 32))
    (s : BioSystem) : DmaStateEq3 s (feedX25519Inputs inp s) := by
  have hPush : ∀ (b : BioSystem) (fid : FifoId) (ws : List (BitVec 32)),
      DmaStateEq3 b (hostPushFifoWords b fid ws) := by
    intro b fid ws
    induction ws generalizing b with
    | nil => exact DmaStateEq3.refl b
    | cons w _ ih =>
        exact DmaStateEq3.trans (s₂ := (stepSystem b (.host (.pushFifo fid w))).1) ⟨rfl, rfl, rfl,
          rfl, rfl⟩ (ih _)
  exact (hPush s 0 inp.1).trans (hPush _ 1 inp.2)

private theorem ghashTaskReady_en3' {t : GhashCore3Task} {s : BioSystem}
    (h : GhashTaskReady t s) : s.coreEnabled.get 3 = true := by
  cases t with | boot => exact h.1 | job _ _ _ _ => exact h.1

/-! ## 2. Headline 1: Arbitrary-Interleaving Joint Functional Correctness (`Safely`) -/

theorem x25519_ghash_3plus1_safely {kW uW : List (BitVec 32)}
    {task3 : GhashCore3Task} {s₀ : BioSystem}
    (hk : kW.length = 8) (hu : uW.length = 8)
    (hR012 : X25519DmaReady012 s₀) (hR3 : GhashTaskReady task3 s₀) :
    let initTagY := ghashMbTagY s₀.shared
    let spec := x25519GhashSpec kW uW task3 initTagY
    let sInit := feedX25519Inputs (kW, uW) s₀
    let Post : BioSystem → Prop := fun sf =>
      X25519DmaInv012 kW uW sf ∧
      GhashDmaInv3 task3 initTagY sf ∧
      TargetImemsLoaded .x25519_3bio sf.shared.imems ∧
      ((sf.cores.get 0).trapped = true → X25519DmaDone012 kW uW sf) ∧
      ((sf.cores.get 0).trapped = false →
        ∀ cid : CoreId, cid ≠ 3 → (sf.cores.get cid).trapped = false)
    Safely (fun s R => ∀ s', StepDma3Plus1 spec s s' → R s') Post sInit ∧
    (∀ evs, (∀ ev ∈ evs, IsX25519GhashEvent ev) → Post (runTrace sInit evs)) := by
  intro initTagY spec sInit Post
  have hEq3 := feedX25519Inputs_dmaStateEq3 (kW, uW) s₀
  exact dma3Plus1_safely_compose spec Post
    (fun s h0 h3 _ => ⟨h0, h3, x25519DmaInv012_imems h0,
      x25519DmaInv012_done_exact h0, x25519DmaInv012_no_pre_done_traps h0⟩)
    sInit (x25519DmaInv012_init hk hu hR012)
    (ghashDmaInv3_eq3 hEq3 (ghashDmaInv3_init hR3))
    (hEq3.2.1.symm.trans (ghashTaskReady_en3' hR3))

/-! ## 3. Headline 2: Global 4-Core Hardware Contention-Freedom -/

theorem x25519_ghash_3plus1_hw_contention_free (kW uW : List (BitVec 32))
    (task3 : GhashCore3Task) (initTagY : GhashBlock) :
    let Inv := fun s => X25519DmaInv012 kW uW s ∧ GhashDmaInv3 task3 initTagY s
    PriorityDemuxRaceFree Inv CoreWritesEvSet CoreWritesEvClr ∧
    FifoSingleWriterReaderFree Inv :=
  dma3Plus1_hw_contention_free (x25519GhashSpec kW uW task3 initTagY)
    (fun _ h0 => (x25519_dma012_contention_free h0).1)
    (fun _ h0 => (x25519_dma012_contention_free h0).2)

/-! ## 4. Headline 3: Universal-Schedule 4-Core Constant-Time + `qImemRam` Framing -/

private theorem ghashTaskReady_eq3 {t : GhashCore3Task} {s₁ s₂ : BioSystem}
    (hEq : DmaStateEq3 s₁ s₂) (hR : GhashTaskReady t s₁) : GhashTaskReady t s₂ := by
  cases t with
  | boot =>
    rcases hR with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hEq.2.1 ▸ h1, hEq.1 ▸ h2, hEq.1 ▸ h3, hEq.1 ▸ h4,
      by simpa [GhashImemOk, hEq.2.2.1] using h5, hEq.2.2.2.2 ▸ h6,
      by simpa [ghashMbCmd, hEq.2.2.2.1] using h7⟩
  | job jobs lastAck curH? spec =>
    rcases hR with ⟨h1, ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩, hKey, hPre⟩
    refine ⟨hEq.2.1 ▸ h1, ⟨hEq.1 ▸ p1, hEq.1 ▸ p2, hEq.1 ▸ p3, hEq.1 ▸ p4,
      by simpa [GhashImemOk, hEq.2.2.1] using p5, hEq.2.2.2.2 ▸ p6,
      by simpa [ghashSramWord, hEq.2.2.1] using p7,
      by simpa [ghashSramWord, hEq.2.2.1] using p8⟩,
      fun h hh => by simpa [GhashCore3KeyInstalled, ghashSramWord, hEq.2.2.1] using hKey h hh, ?_⟩
    cases spec <;>
      simpa [GhashJobPre, ghashMbCmd, ghashMbBody, ghashMbHKey, GhashDmaBufOk,
        GhashExtHasBlocks, hEq.2.2.2.1, hEq.2.2.2.2] using hPre

theorem x25519_ghash_3plus1_universal_ct
    {k₁ u₁ k₂ u₂ : List (BitVec 32)} {t₁ t₂ : GhashCore3Task} {s₁ s₂ : BioSystem}
    (hk₁ : k₁.length = 8) (hu₁ : u₁.length = 8) (hk₂ : k₂.length = 8) (hu₂ : u₂.length = 8)
    (hSh : GhashSamePublicShape t₁ t₂) (hFlt : s₁.shared.filter = s₂.shared.filter)
    (hR012₁ : X25519DmaReady012 s₁) (hR012₂ : X25519DmaReady012 s₂)
    (hR3₁ : GhashTaskReady t₁ s₁) (hR3₂ : GhashTaskReady t₂ s₂)
    (evs : List BioEvent) (hevs : ∀ ev ∈ evs, IsX25519GhashEvent ev) :
    let sA := feedX25519Inputs (k₁, u₁) s₁
    let sB := feedX25519Inputs (k₂, u₂) s₂
    (∀ c : CoreId, bioBdmaObsTrace c sA evs = bioBdmaObsTrace c sB evs) ∧
    (∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs) ∧
    (∀ (stA stB : ImemRamState) (inp : ImemRamIn),
      (qImemRam.stepFn stA.toQ inp.toQ).2 = (qImemRam.stepFn stB.toQ inp.toQ).2) := by
  intro sA sB
  let specA := x25519GhashSpec k₁ u₁ t₁ (ghashMbTagY s₁.shared)
  let specB := x25519GhashSpec k₂ u₂ t₂ (ghashMbTagY s₂.shared)
  let specU : DmaThreePlusOneSpec true :=
    { Ev012Ok := isCore012Step, Ev3Ok := isCore3Step
      Inv012 := fun s => specA.Inv012 s ∨ specB.Inv012 s
      Inv3 := fun s => specA.Inv3 s ∨ specB.Inv3 s
      ev012_sub := isCore012Step_to_dmaEvent012 true, ev3_sub := isCore3Step_to_dmaEvent3
      inv012_eq := fun s₁ s₂ h012 h =>
        h.elim (fun hA => .inl (specA.inv012_eq s₁ s₂ h012 hA))
          (fun hB => .inr (specB.inv012_eq s₁ s₂ h012 hB))
      inv3_eq := fun s₁ s₂ h3 h =>
        h.elim (fun hA => .inl (specA.inv3_eq s₁ s₂ h3 hA))
          (fun hB => .inr (specB.inv3_eq s₁ s₂ h3 hB))
      inv012_confined := fun s h cid hc3 =>
        h.elim (fun hA => specA.inv012_confined s hA cid hc3)
          (fun hB => specB.inv012_confined s hB cid hc3)
      inv3_confined := fun s h =>
        h.elim (specA.inv3_confined s) (specB.inv3_confined s)
      inv012_step := fun s ev h hev he =>
        h.elim (fun hA => .inl (specA.inv012_step s ev hA hev he))
          (fun hB => .inr (specB.inv012_step s ev hB hev he))
      inv3_step := fun s ev h hev =>
        h.elim (fun hA => .inl (specA.inv3_step s ev hA hev))
          (fun hB => .inr (specB.inv3_step s ev hB hev)) }
  have hEq3A := feedX25519Inputs_dmaStateEq3 (k₁, u₁) s₁
  have hEq3B := feedX25519Inputs_dmaStateEq3 (k₂, u₂) s₂
  have hR3A := ghashTaskReady_eq3 hEq3A hR3₁
  have hR3B := ghashTaskReady_eq3 hEq3B hR3₂
  have hProj012Ok : ∀ ev ∈ projectDma012 true evs, isCore012Step ev := fun ev hev => by
    have ⟨hm, hf⟩ := List.mem_filter.mp hev
    rcases hevs ev hm with h0 | h3 | hN
    · exact h0
    · exact absurd ⟨hf, isCore3Step_to_dmaEvent3 ev h3⟩
        (isDmaEvent012_isDmaEvent3_disjoint true ev)
    · cases ev <;> simp_all [isEventNeutral, isDmaEvent012]
  have hProj3Ok : ∀ ev ∈ projectDma3 evs, isCore3Step ev := fun ev hev => by
    have ⟨hm, hf⟩ := List.mem_filter.mp hev
    rcases hevs ev hm with h0 | h3 | hN
    · exact absurd ⟨isCore012Step_to_dmaEvent012 true ev h0, hf⟩
        (isDmaEvent012_isDmaEvent3_disjoint true ev)
    · exact h3
    · cases ev <;> simp_all [isEventNeutral, isDmaEvent3]
  have hCt012 := x25519_dma012_universal_ct hk₁ hu₁ hk₂ hu₂ hR012₁ hR012₂
    (projectDma012 true evs) hProj012Ok
  have hCt3 := ghash_dma3_universal_ct hSh (by rw [← hEq3A.2.2.2.2, ← hEq3B.2.2.2.2, hFlt])
    hR3A hR3B (projectDma3 evs) hProj3Ok
  obtain ⟨hObs, hPc⟩ := dma3Plus1_universal_ct_compose specU sA sB evs
    (.inl (x25519DmaInv012_init hk₁ hu₁ hR012₁))
    (.inl (ghashDmaInv3_eq3 hEq3A (ghashDmaInv3_init hR3₁)))
    (.inr (x25519DmaInv012_init hk₂ hu₂ hR012₂))
    (.inr (ghashDmaInv3_eq3 hEq3B (ghashDmaInv3_init hR3₂)))
    (ghashTaskReady_en3' hR3A) (ghashTaskReady_en3' hR3B) hevs
    (fun c hc => (hCt012 c hc).1) hCt3.1 (fun c hc => (hCt012 c hc).2) hCt3.2
  exact ⟨hObs, hPc, qImemRam_obs_irrelevant⟩

/-! ## 5. Headline 4: Joint 4-Core `AllCoresFair` Fair Termination -/

theorem x25519_ghash_3plus1_coreFair_liveness {kW uW : List (BitVec 32)}
    {task3 : GhashCore3Task} {s₀ : BioSystem} (sched : Nat → BioEvent)
    (hk : kW.length = 8) (hu : uW.length = 8)
    (hR012 : X25519DmaReady012 s₀) (hR3 : GhashTaskReady task3 s₀)
    (hSched : ∀ i, IsX25519GhashEvent (sched i)) (hFair : AllCoresFair sched) :
    let initTagY := ghashMbTagY s₀.shared
    let tr := schedTrace (feedX25519Inputs (kW, uW) s₀) sched
    BioLeadsTo (fun _ => True) (fun i => X25519DmaDone012 kW uW (tr i)) ∧
    BioLeadsTo (fun _ => True) (fun i => GhashTaskDone task3 initTagY (tr i)) ∧
    BioLeadsTo (fun _ => True)
      (fun i => X25519DmaDone012 kW uW (tr i) ∧ GhashTaskDone task3 initTagY (tr i)) := by
  intro initTagY tr
  have hEq3 := feedX25519Inputs_dmaStateEq3 (kW, uW) s₀
  have hL := dma3Plus1_coreFair_liveness_compose (x25519GhashSpec kW uW task3 initTagY)
    (x25519_dma012_liveness kW uW) (ghash_dma3_liveness task3 initTagY)
    (feedX25519Inputs (kW, uW) s₀) sched
    (x25519DmaInv012_init hk hu hR012)
    (ghashDmaInv3_eq3 hEq3 (ghashDmaInv3_init hR3))
    (hEq3.2.1.symm.trans (ghashTaskReady_en3' hR3)) hSched hFair
  rwa [x25519_dma012_liveness_Done, ghash_dma3_liveness_Done] at hL

/-! ## 6. Headline 5: Persistent Core `3` Multi-Job Re-Entrancy Across Cluster `012` Reloads -/

theorem x25519_ghash_3plus1_persistent_multijob
    {s : BioSystem} {jobs lastAck : BitVec 32} {curH? : Option GhashBlock}
    (hEn3 : s.coreEnabled.get 3 = true)
    (hPoll : GhashCore3PollReady (s.cores.get 3) s.shared jobs lastAck)
    (hKey : ∀ h, curH? = some h → GhashCore3KeyInstalled s.shared h)
    (im0 im1 im2 : List (BitVec 32)) :
    let sf := runTrace s (dmaHostReload012Evs true im0 im1 im2)
    DmaStateEq3 s sf ∧
    sf.coreEnabled.get 3 = true ∧
    GhashCore3PollReady (sf.cores.get 3) sf.shared jobs lastAck ∧
    (∀ h, curH? = some h → GhashCore3KeyInstalled sf.shared h) ∧
    (∀ c : CoreId, c ≠ 3 → sf.coreEnabled.get c = true ∧ sf.cores.get c = (s.cores.get c).reset) ∧
    (∀ f : FifoId, (sf.shared.fifos.get f).entries = []) ∧
    sf.shared.eventBits = 0#24 := by
  obtain ⟨hEq3, hC, hF, hEb, _, _, _⟩ := dmaHostReload012Evs_preserves_3 s im0 im1 im2 hEn3
  rcases hPoll with ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩
  exact ⟨hEq3, hEq3.2.1 ▸ hEn3,
    ⟨hEq3.1 ▸ p1, hEq3.1 ▸ p2, hEq3.1 ▸ p3, hEq3.1 ▸ p4,
      by simpa [GhashImemOk, hEq3.2.2.1] using p5, hEq3.2.2.2.2 ▸ p6,
      by simpa [ghashSramWord, hEq3.2.2.1] using p7,
      by simpa [ghashSramWord, hEq3.2.2.1] using p8⟩,
    fun h hh => by simpa [GhashCore3KeyInstalled, ghashSramWord, hEq3.2.2.1] using hKey h hh,
    hC, hF, hEb⟩

/-! ## 7. Headline 6: Joint 4-Core Fabricated `1,202`-FF Quartz `qPicoRv32` RTL Lift -/

theorem x25519_ghash_3plus1_qPicoRv32_lift
    {kW uW : List (BitVec 32)} {task3 : GhashCore3Task} {s : BioSystem}
    (hInv012 : X25519DmaInv012 kW uW s) (hR3 : GhashTaskReady task3 s) :
    (∀ (cid : CoreId) (_hc3 : cid ≠ 3) (q₀ : PicoRv32State) (envs : Nat → BioCoreEnv)
      (readys : Nat → Bool) (t0 n : Nat),
      BusLive readys → CoreBoundaryRel cid q₀ (s.cores.get cid) s.shared →
      (∀ c sh t, X25519_3BioCoreReach cid (s.cores.get cid) s.shared c sh →
        StepPrecondStream cid c sh (envs t)) →
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
        (c' : BioCoreState) (sh' : BioSharedState),
        K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
        bioCoreSteps cid (s.cores.get cid) s.shared stepEnvs = (c', sh') ∧
        runPicoCoreStream cid q₀ s.shared envs readys t0 K = (q', sh') ∧
        CoreBoundaryRel cid q' c' sh' ∧
        TargetImemsLoaded .x25519_3bio sh'.imems ∧
        DmaStateEq3 s { s with cores := s.cores.set cid c', shared := sh' } ∧
        NoQuantumAccess cid c' sh' ∧
        (c'.trapped = true → cid = 0 ∧
          (sh'.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords kW uW ∧
          (sh'.fifos.get ⟨3, by decide⟩).entries.length = 1)) ∧
    (∀ (q₃ : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat),
      BusLive readys → CoreBoundaryRel 3 q₃ (s.cores.get 3) s.shared →
      (∀ t, (envs t).quantum = false) →
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
        (c' : BioCoreState) (sh' : BioSharedState),
        K ≥ ghashTaskSteps task3 ∧ stepEnvs.length = ghashTaskSteps task3 ∧
        StreamSampleAligned envs t0 K stepEnvs ∧
        bioCoreSteps 3 (s.cores.get 3) s.shared stepEnvs = (c', sh') ∧
        runPicoCoreStream 3 q₃ s.shared envs readys t0 K = (q', sh') ∧
        CoreBoundaryRel 3 q' c' sh' ∧
        DmaStateEq012 s { s with cores := s.cores.set 3 c', shared := sh' } ∧
        GhashTaskDone task3 (ghashMbTagY s.shared)
          { s with cores := s.cores.set 3 c', shared := sh' }) :=
  ⟨fun cid hc3 => x25519_dma012_qPicoRv32_core_lift cid hc3 hInv012,
   fun q₃ => ghash_dma3_qPicoRv32_core_lift hR3 q₃⟩

/-! ## 8. Headline 7: Constructive Non-Vacuity Witness -/

private noncomputable def loadImemWords3Plus1 : List (BitVec 32) → Nat → Imem
  | [], _ => {}
  | w :: rest, idx => (loadImemWords3Plus1 rest (idx + 1)).writeWord (BitVec.ofNat 10 idx) w

private theorem loadImemWords3Plus1_read :
    ∀ (ws : List (BitVec 32)) (base i : Nat) (hi : i < ws.length),
      base + ws.length ≤ 1024 →
      (loadImemWords3Plus1 ws base).readWord (BitVec.ofNat 10 (base + i)) = ws[i]
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | w :: rest, base, 0, _, _ => by
    simpa [loadImemWords3Plus1] using
      WordMem.readWord_writeWord_same (loadImemWords3Plus1 rest (base + 1)) _ w
  | w :: rest, base, i' + 1, hi, hfit => by
    have hne : BitVec.ofNat 10 base ≠ BitVec.ofNat 10 (base + (i' + 1)) := fun heq => by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      simp at hi hfit
      omega
    simp only [loadImemWords3Plus1, List.getElem_cons_succ]
    rw [WordMem.readWord_writeWord_ne _ hne, show base + (i' + 1) = (base + 1) + i' by omega]
    exact loadImemWords3Plus1_read rest (base + 1) i' (by grind) (by grind)

theorem x25519_ghash_3plus1_init_exists :
    ∃ (sBoot sJob : BioSystem),
      X25519DmaReady012 sBoot ∧ GhashTaskReady .boot sBoot ∧
      X25519DmaReady012 sJob ∧
      GhashTaskReady
        (.job 0#32 0#32 none
          (.oneShot 1#32 0x50000080#32 (words4ToGhashBlock katTc2H)
            (katTc2Blocks.map words4ToGhashBlock) true true))
        sJob := by
  obtain ⟨c3₀, sh3₀, hnt3, hnp3, hpc3, him3, hflt3, hcmd3, _, hop3, hptr3, hnum3, hf0, hf1,
    hhk3, hbuf3, hdma3⟩ := ghash_c3_init_exists
  let im0 := loadImemWords3Plus1 (imemWordsOfImage x25519_3core_c0) 0
  let im1 := loadImemWords3Plus1 (imemWordsOfImage x25519_3core_c1) 0
  let im2 := loadImemWords3Plus1 (imemWordsOfImage x25519_3core_c2) 0
  have hIm012 : ∀ im3, TargetImemsLoaded .x25519_3bio ⟨im0, im1, im2, im3⟩ := by
    intro im3 cid img hImg
    rcases cid with ⟨_ | _ | _ | _ | _, _⟩
    · cases hImg
      intro i hi
      simpa [im0, Vec4.get] using loadImemWords3Plus1_read _ 0 i hi (by decide +kernel)
    · cases hImg
      intro i hi
      simpa [im1, Vec4.get] using loadImemWords3Plus1_read _ 0 i hi (by decide +kernel)
    · cases hImg
      intro i hi
      simpa [im2, Vec4.get] using loadImemWords3Plus1_read _ 0 i hi (by decide +kernel)
    · cases hImg
    · omega
  let mkSys : BioCoreState → Imem → WordMem 30 → FilterConfig → BioSystem := fun c3 im3 ext flt =>
    { cores := ⟨{}, {}, {}, c3⟩, coreEnabled := Vec4.replicate true
      shared := { fifos := Vec4.replicate {}, gpio := {}, eventBits := 0#24, fifoEvents := {}
                  imems := ⟨im0, im1, im2, im3⟩, extMem := ext, filter := flt, irqCfg := {} } }
  have hMkR012 : ∀ c3 im3 ext flt, X25519DmaReady012 (mkSys c3 im3 ext flt) := fun _ im3 _ _ => by
    refine ⟨fun c hc => ?_, fun f => ?_, rfl, rfl, hIm012 im3⟩
    · rcases c with ⟨_ | _ | _ | _ | _, _⟩ <;>
        first | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | exact absurd rfl hc | omega
    · rcases f with ⟨_ | _ | _ | _ | _, _⟩ <;> first | rfl | omega
  let sBoot := mkSys c3₀ (sh3₀.imems.get 3)
    (sh3₀.extMem.writeWord ((0x50000004#32).extractLsb' 2 30) 0#32) sh3₀.filter
  have hBootExec := ghash_c3_boot_exec (List.replicate ghashBootSteps 0#30) (by simp)
    hnt3 hnp3 hpc3 him3 hflt3
  rcases hRun5 : bioCoreSteps 3 c3₀ sh3₀
      ((List.replicate ghashBootSteps 0#30).map fun clk =>
        { quantum := false, clkCount := clk }) with
    ⟨c3Poll, sh3Poll⟩
  rw [hRun5] at hBootExec
  rcases hBootExec with ⟨hPoll3, hIso5, hExtPres5⟩
  let sJob := mkSys c3Poll (sh3Poll.imems.get 3) sh3Poll.extMem sh3Poll.filter
  have hExtEq : ∀ a : BitVec 32, 0x1000 ≤ a.toNat → a.toNat % 4 = 0 →
      sJob.shared.extMem.readWord (a.extractLsb' 2 30) =
        sh3₀.extMem.readWord (a.extractLsb' 2 30) :=
    fun a hge hmod => hExtPres5 (a.extractLsb' 2 30) (by
      have hExt : (a.extractLsb' 2 30).toNat = a.toNat / 4 := by
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        have := a.isLt
        omega
      have hApp : (a.extractLsb' 2 30 ++ 0#2).toNat = 4 * (a.extractLsb' 2 30).toNat := by
        simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero,
          Nat.shiftLeft_eq]
        omega
      omega)
  have hBodyEq : ∀ i : Fin 16, ghashMbBody sJob.shared i = ghashMbBody sh3₀ i := fun i =>
    hExtEq (0x5000000C#32 + BitVec.ofNat 32 (4 * i.val))
      (by
          have := i.isLt
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega)
      (by
          have := i.isLt
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega)
  refine ⟨sBoot, sJob, hMkR012 ..,
    ⟨rfl, hnt3, hnp3, hpc3, him3, hflt3, WordMem.readWord_writeWord_same ..⟩,
    hMkR012 ..,
    ⟨rfl, hPoll3, (fun _ h => nomatch h), ⟨by decide,
      (hExtEq 0x50000004#32 (by decide) (by decide)).trans hcmd3,
      (hBodyEq ⟨0, by decide⟩).trans hop3, (hBodyEq ⟨2, by decide⟩).trans hptr3,
      (hBodyEq ⟨3, by decide⟩).trans hnum3, (hBodyEq ⟨4, by decide⟩).symm ▸ hf0,
      (hBodyEq ⟨4, by decide⟩).symm ▸ hf1, hIso5.2.2.2.2.1.symm ▸ hbuf3,
      fun i hi => by
        have hL : (ghashBlocksToWords (katTc2Blocks.map words4ToGhashBlock)).length =
          8 := by decide +kernel
        have hi8 : i < 8 := hL ▸ hi
        rw [hExtEq (0x50000080#32 + BitVec.ofNat 32 (4 * i))
          (by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega)
          (by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega)]
        exact hdma3 i hi,
      by
        unfold ghashMbHKey
        rw [hBodyEq ⟨5, by decide⟩, hBodyEq ⟨6, by decide⟩,
          hBodyEq ⟨7, by decide⟩, hBodyEq ⟨8, by decide⟩]
        exact hhk3⟩⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
