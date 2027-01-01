/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ParamThreePlusOne
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.GhashCluster3
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam

/-!
# Single-Source Core `3` Persistent GHASH Cluster Bundle (`BioCrypto.Ghash.Core3ClusterBundle`)

Proves BaoWeb's persistent Core `3` Shoup-22 BDMA GHASH worker (`ghash_shoup22_dma_c3`) **ONCE** as
a reusable `KrakenKit.Cluster3Bundle cfg` valid for **any** `cfg : PartitionCfg3Plus1` with
`cfg.en3 = true` (both `fifo3ToCluster3 = false` and `fifo3ToCluster3 = true`):

1. **`ghashCore3Bundle cfg hEn3 : Cluster3Bundle cfg`**: discharges Core `3` confinement,
   BDMA/FIFO/event framing, universal-schedule `(pc, busAddr?, status)` + `corePcTrace` CT, and
   `AllCoresFair` liveness once, reusing `Ghash.*` / `BaoWeb3Plus1.GhashCluster3`.
2. **`ghashCore3_reload_preserves_poll`** & **`ghashCore3_persistent_multijob_nist`**:
   persistent multi-job NIST SP 800-38D correctness across arbitrary Cluster `012` reloads.
3. **`ghashCore3_qPicoRv32_lift`**: fabricated `1,202`-FF Quartz `qPicoRv32` Core `3` RTL lift.
4. **`compose_with_ghash_core3`**: one-shot `Cluster012Bundle cfg → Ghash3Plus1Package`.
5. **`ghashCore3_init_components`**: reusable constructive Core `3` boot + NIST TC2 witness factory.

Zero Kraken TCB types appear anywhere in any exported signature.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash

open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32 (PicoRv32State)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. Zero-Kraken-TCB Equivalence, Confinement & Liveness Bridges -/

private theorem dma012_to_stateEq012Cfg (cfg : PartitionCfg3Plus1) {s₁ s₂ : BioSystem}
    (h : DmaStateEq012 s₁ s₂) : StateEq012Cfg cfg s₁ s₂ :=
  ⟨h.1, h.2.1, h.2.2.1, fun _ _ => by rw [h.2.2.2.1], h.2.2.2.2.1, h.2.2.2.2.2⟩

private theorem ghashCore3_no_ev_fifo_of_confined {s : BioSystem}
    (hc3 : DmaCore3ConfinedAt (s.cores.get 3) s.shared) :
    ¬ CoreWritesEvSet 3 s ∧ ¬ CoreWritesEvClr 3 s ∧
    ∀ fid : FifoId, ¬ CoreWritesFifo 3 fid s ∧ ¬ CoreReadsFifo 3 fid s := by
  have hFif : ∀ (fid : FifoId) (rd : Kraken.RISCV.Reg),
      rd ≠ .x16 → rd ≠ .x17 → rd ≠ .x18 → rd ≠ .x19 → regToFifo? rd ≠ some fid := by
    intro fid rd h16 h17 h18 h19 heq
    cases rd <;> first | exact h16 rfl | exact h17 rfl | exact h18 rfl | exact h19 rfl |
      simp [regToFifo?] at heq
  unfold DmaCore3ConfinedAt at hc3
  cases ht : (s.cores.get 3).trapped with
  | true =>
    exact ⟨fun h => absurd (ht.symm.trans h.2.1) (by decide),
      fun h => absurd (ht.symm.trans h.2.1) (by decide),
      fun _ => ⟨fun h => absurd (ht.symm.trans h.2.1) (by decide),
        fun h => absurd (ht.symm.trans h.2.1) (by decide)⟩⟩
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc3
    cases hpw : (s.cores.get 3).pendingWb with
    | some wb =>
      simp only [hpw] at hc3
      exact ⟨fun ⟨_, _, hw⟩ => hc3.2.2.2.2.2.2.2.2.2.1 (by simpa [hpw] using hw),
        fun ⟨_, _, hw⟩ => hc3.2.2.2.2.2.2.2.2.2.2 (by simpa [hpw] using hw),
        fun fid => ⟨fun ⟨_, _, hw⟩ =>
          hFif fid wb.rd hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2.1 (by simpa [hpw] using hw),
          fun ⟨_, _, h, _⟩ => by
            rw [hpw] at h
            cases h⟩⟩
    | none =>
      simp only [hpw] at hc3
      cases hdec : bioDecode (bioFetchHalf 3 s.shared ((s.cores.get 3).pc &&& ~~~1#32))
          (bioFetchWord32 3 s.shared ((s.cores.get 3).pc &&& ~~~1#32)) with
      | none =>
        exact ⟨fun ⟨_, _, hw⟩ => by simp only [hpw, hdec] at hw,
          fun ⟨_, _, hw⟩ => by simp only [hpw, hdec] at hw,
          fun _ => ⟨fun ⟨_, _, hw⟩ => by simp only [hpw, hdec] at hw,
            fun ⟨_, _, _, hr⟩ => by simp only [hdec] at hr⟩⟩
      | some d =>
        simp only [hdec] at hc3
        refine ⟨fun ⟨_, _, hw⟩ =>
            (hc3.2.2.1 .x28 (by simpa only [hpw, hdec] using hw)).2.2.2.2.2.2.2.2.2.1 rfl,
          fun ⟨_, _, hw⟩ =>
            (hc3.2.2.1 .x29 (by simpa only [hpw, hdec] using hw)).2.2.2.2.2.2.2.2.2.2 rfl,
          fun fid => ⟨fun ⟨_, _, hw⟩ => ?_, fun ⟨_, _, _, hr⟩ => ?_⟩⟩
        · simp only [hpw, hdec] at hw
          cases hrd : d.rd with
          | none => simp [hrd] at hw
          | some rd =>
            simp only [hrd] at hw
            have hk := hc3.2.2.1 rd hrd
            exact hFif fid rd hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1 hw
        · simp only [hdec] at hr
          change (bioFifoRdMask d).getLsbD fid.val = true at hr
          simp [hc3.1] at hr

public section

theorem ghashStateEq3Cfg_to_dma3 {cfg : PartitionCfg3Plus1} {s₁ s₂ : BioSystem}
    (h : StateEq3Cfg cfg s₁ s₂) : DmaStateEq3 s₁ s₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem ghashTaskReady_en3_true {t : GhashCore3Task} {s : BioSystem}
    (h : GhashTaskReady t s) : s.coreEnabled.get 3 = true := by
  cases t with
  | boot => exact h.1
  | job _ _ _ _ => exact h.1

theorem ghashCore3_confined_cfg (cfg : PartitionCfg3Plus1)
    {task : GhashCore3Task} {initTagY : GhashBlock} {s : BioSystem}
    (hInv : GhashDmaInv3 task initTagY s) :
    Core3StepConfinedCfg cfg s ∧
    (s.coreEnabled.get 3 = true → NoQuantumAccess 3 (s.cores.get 3) s.shared) := by
  have hC := ghash_dma3_confined hInv
  refine ⟨fun s' clk h3 => ?_, fun _ => hC.2⟩
  have h3d := ghashStateEq3Cfg_to_dma3 h3
  have hStep1 := stepCore_dma3_confined clk h3d hC.1
  have hStep2 := stepCore_dma3_confined clk (.refl s')
    (ghash_dma3_confined (ghashDmaInv3_eq3 h3d hInv)).1
  refine ⟨hStep1.1, hStep1.2.1,
    ⟨hStep1.2.2.1.1, hStep1.2.2.1.2.1, hStep1.2.2.1.2.2.1, fun hT => ?_,
     hStep1.2.2.1.2.2.2.1, hStep1.2.2.1.2.2.2.2⟩,
    dma012_to_stateEq012Cfg cfg hStep2.2.2.2.1,
    hStep2.2.2.2.2.1, hStep2.2.2.2.2.2.1, hStep2.2.2.2.2.2.2⟩
  rw [hStep1.2.2.2.1.2.2.2.1.symm, hStep2.2.2.2.1.2.2.2.1.symm]
  exact h3.2.2.2.1 hT

theorem ghashCore3_no_ev_fifo {task : GhashCore3Task} {initTagY : GhashBlock} {s : BioSystem}
    (hInv : GhashDmaInv3 task initTagY s) :
    ¬ CoreWritesEvSet 3 s ∧ ¬ CoreWritesEvClr 3 s ∧
    ∀ fid : FifoId, ¬ CoreWritesFifo 3 fid s ∧ ¬ CoreReadsFifo 3 fid s :=
  ghashCore3_no_ev_fifo_of_confined (ghash_dma3_confined hInv).1

theorem ghashCore3_busObsTrace_eq_bdma (cid : CoreId) (s : BioSystem) (evs : List BioEvent) :
    bioBusObsTrace cid s evs = bioBdmaObsTrace cid s evs := by
  induction evs generalizing s with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | coreStep c clk =>
      simp only [bioBusObsTrace, bioBdmaObsTrace, ih]
      rfl
    | _ => exact ih _

noncomputable def ghashCore3LivenessCfg (cfg : PartitionCfg3Plus1)
    (task : GhashCore3Task) (initTagY : GhashBlock) :
    ParamClusterLiveness3 cfg isCore3Step (GhashDmaInv3 task initTagY) :=
  let base := ghash_dma3_liveness task initTagY
  { Done := GhashTaskDone task initTagY
    rank := base.rank
    rank_eq3 := fun s₁ s₂ h3 => base.rank_eq3 s₁ s₂ (ghashStateEq3Cfg_to_dma3 h3)
    done_eq3 := fun s₁ s₂ h3 hD => by
      rw [← ghash_dma3_liveness_Done task initTagY] at hD ⊢
      exact base.done_eq3 s₁ s₂ (ghashStateEq3Cfg_to_dma3 h3) hD
    done_of_zero := fun s hI hz => by
      rw [← ghash_dma3_liveness_Done task initTagY]
      exact base.done_of_zero s hI hz
    rank_noninc := base.rank_noninc
    step_dec := base.step_dec }

theorem ghashCore3LivenessCfg_Done (cfg : PartitionCfg3Plus1)
    (task : GhashCore3Task) (initTagY : GhashBlock) :
    (ghashCore3LivenessCfg cfg task initTagY).Done = GhashTaskDone task initTagY := by
  rfl

end

@[expose] public section

/-! ## 2. Single-Source `ghashCore3Bundle` -/

/-- Core `3` GHASH instance parameter `(task, initTagY)` for `ghashCore3Bundle`. -/
abbrev GhashCore3Inst : Type := GhashCore3Task × GhashBlock

/-- **Single-Source Core `3` Persistent GHASH Bundle (`ghashCore3Bundle`):**
Proves Core `3` confinement, BDMA/FIFO/event isolation, universal-schedule CT, and `CoreFair`
liveness **ONCE** for ANY `cfg : PartitionCfg3Plus1` with `cfg.en3 = true`. -/
noncomputable def ghashCore3Bundle (cfg : PartitionCfg3Plus1) (hEn3 : cfg.en3 = true) :
    Cluster3Bundle cfg where
  Inst := GhashCore3Inst
  SamePub := fun p₁ p₂ => GhashSamePublicShape p₁.1 p₂.1
  Ready := fun p s => GhashTaskReady p.1 s ∧ ghashMbTagY s.shared = p.2
  Inv := fun p s => GhashDmaInv3 p.1 p.2 s
  Done := fun p s => GhashTaskDone p.1 p.2 s
  EvOk := isCore3Step
  ev_sub := fun _ ⟨_, hEq⟩ => by
    subst hEq
    rfl
  ready_en3 := fun _ _ hR => (ghashTaskReady_en3_true hR.1).trans hEn3.symm
  ready_to_inv := fun _ _ hR => hR.2 ▸ ghashDmaInv3_init hR.1
  inv_eq := fun _ _ _ h3 hI => ghashDmaInv3_eq3 (ghashStateEq3Cfg_to_dma3 h3) hI
  inv_confined := fun _ _ hI => ghashCore3_confined_cfg cfg hI
  inv_step := fun _ _ _ hI hev => ghash_dma3_step_preserves hI hev
  inv_no_ev := fun _ _ hI => ⟨(ghashCore3_no_ev_fifo hI).1, (ghashCore3_no_ev_fifo hI).2.1⟩
  inv_no_fifo := fun _ _ hI f _ => (ghashCore3_no_ev_fifo hI).2.2 f
  liveness := fun p => ghashCore3LivenessCfg cfg p.1 p.2
  liveness_done := fun p => ghashCore3LivenessCfg_Done cfg p.1 p.2
  ct := fun _ _ s₁ s₂ evs hSh hFlt hR₁ hR₂ hevs => by
    rw [ghashCore3_busObsTrace_eq_bdma, ghashCore3_busObsTrace_eq_bdma]
    exact ghash_dma3_universal_ct hSh hFlt hR₁.1 hR₂.1 evs hevs

/-! ## 3. Persistent Multi-Job Reload Preservation & Quartz `qPicoRv32` RTL Lift -/

/-- Host overlay reload of Cluster `012` preserves Core `3` state, `GhashCore3PollReady`, and
`GhashCore3KeyInstalled` bit-for-bit for ANY `cfg` with `en3 = true`. -/
theorem ghashCore3_reload_preserves_poll (cfg : PartitionCfg3Plus1) (hEn3 : cfg.en3 = true)
    {s : BioSystem} {jobs lastAck : BitVec 32} {curH? : Option GhashBlock}
    (hEn : s.coreEnabled.get 3 = true)
    (hPoll : GhashCore3PollReady (s.cores.get 3) s.shared jobs lastAck)
    (hKey : ∀ h, curH? = some h → GhashCore3KeyInstalled s.shared h)
    (im0 im1 im2 : List (BitVec 32)) :
    let sf := runTrace s (hostReload012CfgEvs cfg im0 im1 im2)
    StateEq3Cfg cfg s sf ∧ sf.coreEnabled.get 3 = true ∧
    GhashCore3PollReady (sf.cores.get 3) sf.shared jobs lastAck ∧
    (∀ h, curH? = some h → GhashCore3KeyInstalled sf.shared h) ∧
    (∀ c : CoreId, c ≠ 3 → sf.coreEnabled.get c = true ∧ sf.cores.get c = (s.cores.get c).reset) ∧
    (∀ f : FifoId, (cfg.fifo3ToCluster3 = true → f ≠ 3) →
      (sf.shared.fifos.get f).entries = []) ∧
    sf.shared.eventBits = 0#24 := by
  dsimp only
  obtain ⟨hEq3, hC, hF, hEb, _, _, _, _⟩ :=
    hostReload012CfgEvs_preserves_3 cfg s im0 im1 im2 (hEn.trans hEn3.symm)
  rcases hPoll with ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩
  exact ⟨hEq3, hEq3.2.1 ▸ hEn,
    ⟨hEq3.1 ▸ p1, hEq3.1 ▸ p2, hEq3.1 ▸ p3, hEq3.1 ▸ p4,
      by simpa [GhashImemOk, hEq3.2.2.1] using p5,
      by simpa [hEq3.2.2.2.2.2] using p6,
      by simpa [ghashSramWord, hEq3.2.2.1] using p7,
      by simpa [ghashSramWord, hEq3.2.2.1] using p8⟩,
    fun h hh => by simpa [GhashCore3KeyInstalled, ghashSramWord, hEq3.2.2.1] using hKey h hh,
    hC, hF, hEb⟩

/-- Persistent Core `3` multi-job NIST SP 800-38D soundness across Cluster `012` reloads. -/
theorem ghashCore3_persistent_multijob_nist
    (cfg : PartitionCfg3Plus1) (hEn3 : cfg.en3 = true)
    (hostPrep : BioSharedState → GhashJobSpec → BioSharedState)
    (hPrepSram : ∀ sh j, (hostPrep sh j).imems = sh.imems ∧ (hostPrep sh j).filter = sh.filter)
    (hPrepTag : ∀ sh j, ghashMbTagY (hostPrep sh j) = ghashMbTagY sh)
    (jobsList : List GhashJobSpec) (clksList : List (List (BitVec 30)))
    (s : BioSystem) (jobsDone lastAck : BitVec 32) (curH? : Option GhashBlock)
    (im0 im1 im2 : List (BitVec 32))
    (hEn : s.coreEnabled.get 3 = true) (hLen : jobsList.length = clksList.length)
    (hClkLens : ∀ (i : Nat) (hi : i < jobsList.length),
      (clksList[i]'(by omega)).length = ghashJobStepCount jobsList[i])
    (hPoll : GhashCore3PollReady (s.cores.get 3) s.shared jobsDone lastAck)
    (hKey : ∀ h, curH? = some h → GhashCore3KeyInstalled s.shared h)
    (hPreAll : ∀ (j : GhashJobSpec) (sh : BioSharedState) (lA : BitVec 32)
      (h? : Option GhashBlock), j ∈ jobsList → GhashJobPre (hostPrep sh j) lA h? j) :
    let sRel := runTrace s (hostReload012CfgEvs cfg im0 im1 im2)
    StateEq3Cfg cfg s sRel ∧
    ∃ (cFin : BioCoreState) (shFin : BioSharedState) (hFin? : Option GhashBlock)
      (lastAckFin : BitVec 32),
      GhashCore3PollReady cFin shFin (jobsDone + BitVec.ofNat 32 jobsList.length) lastAckFin ∧
      (∀ h, hFin? = some h → GhashCore3KeyInstalled shFin h) ∧
      (jobsList.foldl (fun (st : Option GhashBlock × GhashBlock) j =>
          ghashJobNextModel st.1 st.2 j) (curH?, ghashMbTagY s.shared)) =
        (hFin?, ghashMbTagY shFin) := by
  dsimp only
  obtain ⟨hEq3, _, hPollRel, hKeyRel, _, _, _⟩ :=
    ghashCore3_reload_preserves_poll cfg hEn3 hEn hPoll hKey im0 im1 im2
  have hTagEq :
      ghashMbTagY (runTrace s (hostReload012CfgEvs cfg im0 im1 im2)).shared =
        ghashMbTagY s.shared := by
    simp [ghashMbTagY, ghashMbBody, hEq3.2.2.2.2.1]
  rw [← hTagEq]
  exact ⟨hEq3, ghash_c3_persistent_multijob_exec hostPrep hPrepSram hPrepTag jobsList clksList
    ((runTrace s (hostReload012CfgEvs cfg im0 im1 im2)).cores.get 3)
    (runTrace s (hostReload012CfgEvs cfg im0 im1 im2)).shared
    jobsDone lastAck curH? hLen hClkLens hPollRel hKeyRel hPreAll⟩

/-- Fabricated `1,202`-FF Quartz `qPicoRv32` Core `3` RTL lift with `StateEq012Cfg cfg` framing. -/
theorem ghashCore3_qPicoRv32_lift (cfg : PartitionCfg3Plus1)
    {task : GhashCore3Task} {s : BioSystem} (hR : GhashTaskReady task s)
    (q₃ : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel 3 q₃ (s.cores.get 3) s.shared)
    (hNoQEnv : ∀ t, (envs t).quantum = false) :
    let steps := ghashTaskSteps task
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
      (c' : BioCoreState) (sh' : BioSharedState),
      K ≥ steps ∧ stepEnvs.length = steps ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      bioCoreSteps 3 (s.cores.get 3) s.shared stepEnvs = (c', sh') ∧
      runPicoCoreStream 3 q₃ s.shared envs readys t0 K = (q', sh') ∧
      CoreBoundaryRel 3 q' c' sh' ∧
      StateEq012Cfg cfg s { s with cores := s.cores.set 3 c', shared := sh' } ∧
      GhashTaskDone task (ghashMbTagY s.shared)
        { s with cores := s.cores.set 3 c', shared := sh' } := by
  obtain ⟨K, stepEnvs, q', c', sh', h1, h2, h3, h4, h5, h6, hFr, hDone⟩ :=
    ghash_dma3_qPicoRv32_core_lift hR q₃ envs readys t0 hlive hrel hNoQEnv
  exact ⟨K, stepEnvs, q', c', sh', h1, h2, h3, h4, h5, h6, dma012_to_stateEq012Cfg cfg hFr, hDone⟩

/-! ## 4. One-Shot `compose_with_ghash_core3` Master Composition Theorem -/

/-- Full 8-part `3+1` verification package for any `Cluster012Bundle cfg` paired with Core `3`
`ghash_shoup22_dma_c3`. -/
noncomputable def Ghash3Plus1Package (cfg : PartitionCfg3Plus1) (hEn3 : cfg.en3 = true)
    (b012 : Cluster012Bundle cfg) : Prop :=
  let b3 := ghashCore3Bundle cfg hEn3
  (∀ (a : b012.Inst) (task3 : GhashCore3Task) (s₀ : BioSystem) (evs : List BioEvent),
    b012.Ready a s₀ → GhashTaskReady task3 s₀ → FifoEventsOkCfg cfg s₀.shared.fifoEvents →
    (∀ ev ∈ evs, IsComposedEvent b012 b3 ev) →
    let sf := runTrace s₀ evs
    StateEq012Cfg cfg sf (runTrace s₀ (project012Cfg cfg evs)) ∧
    StateEq3Cfg cfg sf (runTrace s₀ (project3Cfg cfg evs)) ∧
    b012.Inv a sf ∧ GhashDmaInv3 task3 (ghashMbTagY s₀.shared) sf ∧
    sf.coreEnabled.get 3 = true ∧ FifoEventsOkCfg cfg sf.shared.fifoEvents) ∧
  (∀ (a : b012.Inst) (task3 : GhashCore3Task) (s₀ : BioSystem),
    b012.Ready a s₀ → GhashTaskReady task3 s₀ → FifoEventsOkCfg cfg s₀.shared.fifoEvents →
    Safely
      (fun s R => ∀ s', StepParam3Plus1
        (composeSpec b012 b3 a (task3, ghashMbTagY s₀.shared)) s s' → R s')
      (fun s => b012.Inv a s ∧ GhashDmaInv3 task3 (ghashMbTagY s₀.shared) s) s₀) ∧
  (∀ (a : b012.Inst) (task3 : GhashCore3Task) (initTagY : GhashBlock),
    PriorityDemuxRaceFree (fun s => b012.Inv a s ∧ GhashDmaInv3 task3 initTagY s)
      CoreWritesEvSet CoreWritesEvClr ∧
    FifoSingleWriterReaderFree (fun s => b012.Inv a s ∧ GhashDmaInv3 task3 initTagY s)) ∧
  (∀ (s₀ : BioSystem) (evs : List BioEvent) (widx : BitVec 30),
    FilterProtectsWord s₀.shared.filter widx →
    (∀ ev ∈ evs, EventPreservesProtectedExtWord widx ev) →
    (runTrace s₀ evs).shared.extMem.readWord widx = s₀.shared.extMem.readWord widx ∧
    (runTrace s₀ evs).shared.filter = s₀.shared.filter) ∧
  (∀ (a₁ a₂ : b012.Inst) (t₁ t₂ : GhashCore3Task) (s₁ s₂ : BioSystem) (evs : List BioEvent),
    b012.SamePub a₁ a₂ → GhashSamePublicShape t₁ t₂ → s₁.shared.filter = s₂.shared.filter →
    b012.Ready a₁ s₁ → b012.Ready a₂ s₂ → GhashTaskReady t₁ s₁ → GhashTaskReady t₂ s₂ →
    FifoEventsOkCfg cfg s₁.shared.fifoEvents → FifoEventsOkCfg cfg s₂.shared.fifoEvents →
    (∀ ev ∈ evs, IsComposedEvent b012 b3 ev) →
    (∀ c : CoreId, bioBusObsTrace c s₁ evs = bioBusObsTrace c s₂ evs) ∧
    (∀ c : CoreId, corePcTrace c s₁ evs = corePcTrace c s₂ evs) ∧
    (∀ (stA stB : ImemRamState) (inp : ImemRamIn),
      (qImemRam.stepFn stA.toQ inp.toQ).2 = (qImemRam.stepFn stB.toQ inp.toQ).2)) ∧
  (∀ (a : b012.Inst) (task3 : GhashCore3Task) (s₀ : BioSystem) (sched : Nat → BioEvent),
    b012.Ready a s₀ → GhashTaskReady task3 s₀ → FifoEventsOkCfg cfg s₀.shared.fifoEvents →
    (∀ i, IsComposedEvent b012 b3 (sched i)) → AllCoresFair sched →
    let tr := schedTrace s₀ sched
    BioLeadsTo (fun _ => True) (fun i => b012.Done a (tr i)) ∧
    BioLeadsTo (fun _ => True) (fun i => GhashTaskDone task3 (ghashMbTagY s₀.shared) (tr i)) ∧
    BioLeadsTo (fun _ => True)
      (fun i => b012.Done a (tr i) ∧ GhashTaskDone task3 (ghashMbTagY s₀.shared) (tr i))) ∧
  (∀ (s : BioSystem) (jobs lastAck : BitVec 32) (curH? : Option GhashBlock)
    (im0 im1 im2 : List (BitVec 32)),
    s.coreEnabled.get 3 = true →
    GhashCore3PollReady (s.cores.get 3) s.shared jobs lastAck →
    (∀ h, curH? = some h → GhashCore3KeyInstalled s.shared h) →
    let sf := runTrace s (hostReload012CfgEvs cfg im0 im1 im2)
    StateEq3Cfg cfg s sf ∧ sf.coreEnabled.get 3 = true ∧
    GhashCore3PollReady (sf.cores.get 3) sf.shared jobs lastAck ∧
    (∀ h, curH? = some h → GhashCore3KeyInstalled sf.shared h)) ∧
  (∀ (task : GhashCore3Task) (s : BioSystem) (q₃ : PicoRv32State)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat),
    GhashTaskReady task s → BusLive readys → CoreBoundaryRel 3 q₃ (s.cores.get 3) s.shared →
    (∀ t, (envs t).quantum = false) →
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
      (c' : BioCoreState) (sh' : BioSharedState),
      K ≥ ghashTaskSteps task ∧ stepEnvs.length = ghashTaskSteps task ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      bioCoreSteps 3 (s.cores.get 3) s.shared stepEnvs = (c', sh') ∧
      runPicoCoreStream 3 q₃ s.shared envs readys t0 K = (q', sh') ∧
      CoreBoundaryRel 3 q' c' sh' ∧
      StateEq012Cfg cfg s { s with cores := s.cores.set 3 c', shared := sh' } ∧
      GhashTaskDone task (ghashMbTagY s.shared)
        { s with cores := s.cores.set 3 c', shared := sh' })

/-- **One-Shot `Cluster012Bundle ⊗ Ghash` Composer (`compose_with_ghash_core3`).** -/
theorem compose_with_ghash_core3 (cfg : PartitionCfg3Plus1) (hEn3 : cfg.en3 = true)
    (b012 : Cluster012Bundle cfg) : Ghash3Plus1Package cfg hEn3 b012 := by
  let b3 := ghashCore3Bundle cfg hEn3
  obtain ⟨hProj, hSafe, hCont, hFilt, hCt, hLive, _⟩ := compose_clusters_3plus1 b012 b3
  refine ⟨fun a task3 s₀ evs hR0 hR3 hfe hevs => ?_,
    fun a task3 s₀ hR0 hR3 hfe => hSafe a (task3, ghashMbTagY s₀.shared) s₀ hR0 ⟨hR3, rfl⟩ hfe,
    fun a task3 initTagY => hCont a (task3, initTagY),
    hFilt,
    fun a₁ a₂ t₁ t₂ s₁ s₂ evs hS0 hS3 hFlt hR0₁ hR0₂ hR3₁ hR3₂ hfe₁ hfe₂ hevs =>
      let ⟨hObs, hPc⟩ := hCt a₁ a₂ (t₁, ghashMbTagY s₁.shared) (t₂, ghashMbTagY s₂.shared)
        s₁ s₂ evs hS0 hS3 hFlt hR0₁ hR0₂ ⟨hR3₁, rfl⟩ ⟨hR3₂, rfl⟩ hfe₁ hfe₂ hevs
      ⟨hObs, hPc, qImemRam_obs_irrelevant⟩,
    fun a task3 s₀ sched hR0 hR3 hfe hSched hFair =>
      hLive a (task3, ghashMbTagY s₀.shared) s₀ sched hR0 ⟨hR3, rfl⟩ hfe hSched hFair,
    fun s jobs lastAck curH? im0 im1 im2 hEn hPoll hKey =>
      let ⟨h1, h2, h3, h4, _, _, _⟩ :=
        ghashCore3_reload_preserves_poll cfg hEn3 hEn hPoll hKey im0 im1 im2
      ⟨h1, h2, h3, h4⟩,
    fun task s q₃ envs readys t0 hR hLiveB hRel hNoQ =>
      ghashCore3_qPicoRv32_lift cfg hR q₃ envs readys t0 hLiveB hRel hNoQ⟩
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ :=
    hProj a (task3, ghashMbTagY s₀.shared) s₀ evs hR0 ⟨hR3, rfl⟩ hfe hevs
  exact ⟨p1, p2, p3, p4, p5.trans hEn3, p6⟩

/-! ## 5. Reusable Core `3` Non-Vacuity Witness Components -/

/-- Constructive Core `3` boot + NIST TC2 `oneShot` state components, ready to pair with ANY
Cluster `012` cores/IMEMs/FIFOs for zero-boilerplate `init_exists` witnesses. -/
theorem ghashCore3_init_components :
    ∃ (c3Boot c3Job : BioCoreState) (im3Boot im3Job : Imem)
      (extBoot extJob : WordMem 30) (fltBoot fltJob : FilterConfig),
      ∀ (c0 c1 c2 : BioCoreState) (im0 im1 im2 : Imem)
        (en0 en1 en2 : Bool) (fifos : Vec4 BioFifo) (eb : BitVec 24) (fe : FifoEventConfig),
        let mkSys (c3 : BioCoreState) (im3 : Imem) (ext : WordMem 30) (flt : FilterConfig) :
            BioSystem :=
          { cores := ⟨c0, c1, c2, c3⟩, coreEnabled := ⟨en0, en1, en2, true⟩
            shared := { fifos := fifos, gpio := {}, eventBits := eb, fifoEvents := fe
                        imems := ⟨im0, im1, im2, im3⟩, extMem := ext, filter := flt,
                        irqCfg := {} } }
        GhashTaskReady .boot (mkSys c3Boot im3Boot extBoot fltBoot) ∧
        GhashTaskReady
          (.job 0#32 0#32 none
            (.oneShot 1#32 0x50000080#32 (words4ToGhashBlock katTc2H)
              (katTc2Blocks.map words4ToGhashBlock) true true))
          (mkSys c3Job im3Job extJob fltJob) := by
  obtain ⟨c3₀, sh3₀, hnt3, hnp3, hpc3, him3, hflt3, hcmd3, _, hop3, hptr3, hnum3, hf0, hf1,
    hhk3, hbuf3, hdma3⟩ := ghash_c3_init_exists
  have hBootExec := ghash_c3_boot_exec (List.replicate ghashBootSteps 0#30) (by simp)
    hnt3 hnp3 hpc3 him3 hflt3
  rcases hRun : bioCoreSteps 3 c3₀ sh3₀
      ((List.replicate ghashBootSteps 0#30).map fun clk =>
        { quantum := false, clkCount := clk }) with
    ⟨c3Poll, sh3Poll⟩
  rw [hRun] at hBootExec
  rcases hBootExec with ⟨hPoll3, hIso, hExtPres⟩
  have hExtEq : ∀ a : BitVec 32, 0x1000 ≤ a.toNat → a.toNat % 4 = 0 →
      sh3Poll.extMem.readWord (a.extractLsb' 2 30) =
        sh3₀.extMem.readWord (a.extractLsb' 2 30) := fun a hge hmod =>
    hExtPres (a.extractLsb' 2 30) (by
      have hExt : (a.extractLsb' 2 30).toNat = a.toNat / 4 := by
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        have := a.isLt
        omega
      have hApp : (a.extractLsb' 2 30 ++ 0#2).toNat = 4 * (a.extractLsb' 2 30).toNat := by
        simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero,
          Nat.shiftLeft_eq]
        omega
      omega)
  have hBodyEq : ∀ i : Fin 16, ghashMbBody sh3Poll i = ghashMbBody sh3₀ i := fun i =>
    hExtEq (0x5000000C#32 + BitVec.ofNat 32 (4 * i.val))
      (by
        have := i.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega)
      (by
        have := i.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega)
  refine ⟨c3₀, c3Poll, sh3₀.imems.get 3, sh3Poll.imems.get 3,
    sh3₀.extMem.writeWord ((0x50000004#32).extractLsb' 2 30) 0#32, sh3Poll.extMem,
    sh3₀.filter, sh3Poll.filter, fun c0 c1 c2 im0 im1 im2 en0 en1 en2 fifos eb fe => ?_⟩
  refine ⟨⟨rfl, hnt3, hnp3, hpc3, him3, hflt3, WordMem.readWord_writeWord_same ..⟩,
    ⟨rfl, hPoll3, (fun _ h => nomatch h), ⟨by decide,
      (hExtEq 0x50000004#32 (by decide) (by decide)).trans hcmd3,
      (hBodyEq ⟨0, by decide⟩).trans hop3, (hBodyEq ⟨2, by decide⟩).trans hptr3,
      (hBodyEq ⟨3, by decide⟩).trans hnum3, (hBodyEq ⟨4, by decide⟩).symm ▸ hf0,
      (hBodyEq ⟨4, by decide⟩).symm ▸ hf1, hIso.2.2.2.2.1.symm ▸ hbuf3,
      fun i hi => by
        have hLen8 :
            (ghashBlocksToWords (katTc2Blocks.map words4ToGhashBlock)).length = 8 := by
          decide +kernel
        have hi8 : i < 8 := hLen8 ▸ hi
        rw [hExtEq (0x50000080#32 + BitVec.ofNat 32 (4 * i))
          (by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega)
          (by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega)]
        exact hdma3 i hi,
      by
        simp only [↓reduceIte, ghashMbHKey]
        change words4ToGhashBlock
            (ghashMbBody sh3Poll ⟨5, by decide⟩, ghashMbBody sh3Poll ⟨6, by decide⟩,
             ghashMbBody sh3Poll ⟨7, by decide⟩, ghashMbBody sh3Poll ⟨8, by decide⟩) =
          words4ToGhashBlock katTc2H
        rw [hBodyEq ⟨5, by decide⟩, hBodyEq ⟨6, by decide⟩,
          hBodyEq ⟨7, by decide⟩, hBodyEq ⟨8, by decide⟩]
        exact hhk3⟩⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
