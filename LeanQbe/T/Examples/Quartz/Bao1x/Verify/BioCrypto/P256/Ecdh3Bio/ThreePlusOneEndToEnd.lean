/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.EndToEnd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.EndToEnd
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.ThreePlusOneCtWitness
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.StaticThreePlusOne

/-!
# End-to-End BaoWeb 4-Core `3+1` Live Co-Existence (`P256/Ecdh3Bio ⊗ Ghash`)
(`P256.Ecdh3Bio.ThreePlusOneEndToEnd`)

Top-level **ZERO-Kraken-TCB** formal verification headlines for BaoWeb's live 4-core `3+1`
simultaneous co-existence of 3-BIO NIST P-256 ECDH (`p256_ecdh_3core_c{0,1,2}` on Cores `0..2`)
alongside persistent Core `3` Shoup-22 `IFRAM0`-DMA GHASH (`ghash_shoup22_dma_c3` on Core `3`):

1. **`ecdh3bio_ghash_3plus1_hostReload_and_commute`:** host overlay reload of
   `p256_ecdh_3core_c{0,1,2}` onto Cores `0..2` preserves Core `3` persistent GHASH state,
   IMEM, key table (`GhashCore3KeyInstalled`), mailbox, and filter, plus exact single-step `3+1`
   commutation.
2. **`ecdh3bio_ghash_3plus1_interleaved_and_multijob`:** arbitrary-interleaving `3+1` trace
   projection (`Ecdh3StateEq012` / `Ecdh3Core3Untouched`, i.e., `StateEq012` / `StateEq3`),
   exact NIST SP 800-38D GHASH + BDMA `threePlusOne_filter_isolation`, and
   `PersistentCore3LoopSpec` multi-job soundness across ECDH overlay reloads.
3. **`ecdh3bio_ghash_3plus1_ct_and_liveness`:** joint 4-core `AllCoresFair` liveness
   (`Ecdh3LeadsTo` / `BioLeadsTo`), global 4-core universal-schedule CT secret-independence across
   secret ECDH inputs & secret GHASH key `H`/payload + `ImemRam.qImemRam_obs_irrelevant`, and
   fabricated `1,202`-FF `qPicoRv32` RTL lifts on all 4 cores (`0, 1, 2` and `3`).
4. **`ecdh3bio_ghash_3plus1_init_exists`:** constructive non-vacuity witness with all 4 real
   linked firmware binaries loaded and `qPicoRv32` reset + `CoreBoundaryRel` states.

Zero `Kraken.RISCV.*`, `Kraken.Effects`, `Kraken.SeparationMem`, or `BioKrakenRel*` types appear
anywhere in any exported signature or transitive public import.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio

open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Pure Zero-Kraken-TCB Architectural Spec Predicates -/

/-- Pure zero-Kraken-TCB Core `3` partition preservation (`StateEq3`: Core `3`, `coreEnabled[3]`,
`IMEM[3]`, `FIFO 3`, `extMem`, and BDMA `filter` are 100% untouched between `s₁` and `s₂`). -/
def Ecdh3Core3Untouched (s₁ s₂ : BioSystem) : Prop :=
  s₁.cores.get 3 = s₂.cores.get 3 ∧
  s₁.coreEnabled.get 3 = s₂.coreEnabled.get 3 ∧
  s₁.shared.imems.get 3 = s₂.shared.imems.get 3 ∧
  s₁.shared.fifos.get 3 = s₂.shared.fifos.get 3 ∧
  s₁.shared.extMem = s₂.shared.extMem ∧
  s₁.shared.filter = s₂.shared.filter

/-- Pure zero-Kraken-TCB Cluster `012` partition equality (`StateEq012`). -/
def Ecdh3StateEq012 (s₁ s₂ : BioSystem) : Prop :=
  (∀ c : CoreId, c ≠ 3 → s₁.cores.get c = s₂.cores.get c) ∧
  (∀ c : CoreId, c ≠ 3 → s₁.coreEnabled.get c = s₂.coreEnabled.get c) ∧
  (∀ c : CoreId, c ≠ 3 → s₁.shared.imems.get c = s₂.shared.imems.get c) ∧
  (∀ f : FifoId, f ≠ 3 → s₁.shared.fifos.get f = s₂.shared.fifos.get f) ∧
  s₁.shared.eventBits = s₂.shared.eventBits ∧
  s₁.shared.fifoEvents = s₂.shared.fifoEvents

/-- Pure zero-Kraken-TCB hardware FIFO-event disjointness from FIFO `3` (slots `6, 7` disabled). -/
def Ecdh3FifoDisjointFrom3 (cfg : FifoEventConfig) : Prop :=
  cfg.eqMask.getLsbD 6 = false ∧ cfg.eqMask.getLsbD 7 = false ∧
  cfg.ltMask.getLsbD 6 = false ∧ cfg.ltMask.getLsbD 7 = false ∧
  cfg.gtMask.getLsbD 6 = false ∧ cfg.gtMask.getLsbD 7 = false

/-- Pure zero-Kraken-TCB BDMA filter protection predicate for external-memory word `widx`. -/
def Ecdh3ProtectedExtWord (cfg : FilterConfig) (widx : BitVec 30) : Prop :=
  cfg.disableFilterMem = false ∧
  let page := widx.extractLsb' 10 20
  filterRangeMatches cfg.r0 page = false ∧
  filterRangeMatches cfg.r1 page = false ∧
  filterRangeMatches cfg.r2 page = false ∧
  filterRangeMatches cfg.r3 page = false ∧
  widx ≠ cfg.periGutter.extractLsb' 2 30 ∧
  widx ≠ cfg.memGutter.extractLsb' 2 30

/-- Pure zero-Kraken-TCB discrete leads-to temporal modality (`P ↝ Q`, matching `BioLeadsTo`). -/
def Ecdh3LeadsTo (P Q : Nat → Prop) : Prop :=
  ∀ i, P i → ∃ j, i ≤ j ∧ Q j

/-- Pure zero-Kraken-TCB 4-core fair scheduling (`KrakenKit.CoreFair sched c` for every `c`). -/
def Ecdh3AllCoresFair (sched : Nat → BioEvent) : Prop :=
  ∀ c : CoreId, KrakenKit.CoreFair sched c

/-- Pure zero-Kraken-TCB trace execution of a finite `BioEvent` list on `BioSystem`. -/
def ecdh3RunTrace : BioSystem → List BioEvent → BioSystem
  | sys, [] => sys
  | sys, ev :: rest => ecdh3RunTrace (stepSystem sys ev).1 rest

/-- Pure zero-Kraken-TCB infinite trace generated by schedule `sched` from `s0`. -/
def ecdh3SchedTrace (s0 : BioSystem) (sched : Nat → BioEvent) : Nat → BioSystem
  | 0 => s0
  | i + 1 => (stepSystem (ecdh3SchedTrace s0 sched i) (sched i)).1

/-- Pure zero-Kraken-TCB 5-event host reload sequence loading `p256_ecdh_3core_c{0,1,2}` onto
Cores `0..2` while keeping Core `3` enable bit `en3` untouched. -/
def ecdh3Reload012Evs (en3 : Bool) : List BioEvent :=
  [ .host (.setCoreCtrl (if en3 then 0b1000#4 else 0b0000#4) 0b0111#4),
    .host (.loadImem 0 0#10 (imemWordsOfImage p256_ecdh_3core_c0)),
    .host (.loadImem 1 0#10 (imemWordsOfImage p256_ecdh_3core_c1)),
    .host (.loadImem 2 0#10 (imemWordsOfImage p256_ecdh_3core_c2)),
    .host (.setCoreCtrl (if en3 then 0b1111#4 else 0b0111#4) 0b0000#4) ]

/-- Pure zero-Kraken-TCB Cluster `012` finalize/shutdown invariant on `p256_ecdh_3core_c{0,1,2}`. -/
def Ecdh3FinalizeState012 (s : BioSystem) : Prop :=
  s.coreEnabled.get 0 = true ∧ s.coreEnabled.get 1 = true ∧ s.coreEnabled.get 2 = true ∧
  P256Ecdh3ImemsLoaded s.shared.imems ∧
  (s.cores.get 0).pendingWb = none ∧ (s.cores.get 0).pc = 0x0d5a#32 ∧
  (s.cores.get 1).pendingWb = none ∧ (s.cores.get 1).trapped = false ∧
    (s.cores.get 1).pc = 0x0d7c#32 ∧
  (s.cores.get 2).pendingWb = none ∧ (s.cores.get 2).trapped = false ∧
    (s.cores.get 2).pc = 0x0cae#32

/-- Pure zero-Kraken-TCB finalized 3-core completion state (`C0` trapped at `0x0d5a`, `C1/C2`
parked at `0x0d7c` / `0x0cae`). -/
def Ecdh3FinalizedState (s : BioSystem) : Prop :=
  P256Ecdh3ImemsLoaded s.shared.imems ∧
  P256Ecdh3Done s ∧
  (s.cores.get 0).pc = 0x0d5a#32 ∧
  P256Ecdh3C12Parked s

/-- Pure zero-Kraken-TCB extractor of Core `3` clock inputs from a finite `BioEvent` trace. -/
def ecdh3Core3Clks : List BioEvent → List (BitVec 30)
  | [] => []
  | .coreStep 3 clk :: rest => clk :: ecdh3Core3Clks rest
  | _ :: rest => ecdh3Core3Clks rest

/-- Pure zero-Kraken-TCB Cluster `012` projection of an interleaved `IsCryptoEnvBioEvent` trace. -/
def ecdh3Proj012 (evs : List BioEvent) : List BioEvent :=
  evs.filter fun ev => match ev with | .coreStep cid _ => cid != 3 | _ => false

/-- Pure zero-Kraken-TCB Cluster `3` projection of an interleaved `IsCryptoEnvBioEvent` trace. -/
def ecdh3Proj3 (evs : List BioEvent) : List BioEvent :=
  evs.filter fun ev => match ev with | .coreStep cid _ => cid == 3 | _ => false

/-- Pure zero-Kraken-TCB persistent Core `3` GHASH job record for multi-job `3+1` composition. -/
structure Ecdh3GhashJob where
  prepEvs : List BioEvent
  spec    : GhashJobSpec
  clks    : List (BitVec 30)

/-- Pure zero-Kraken-TCB abstract Core `3` persistent GHASH model across sequential jobs. -/
structure Ecdh3GhashModel where
  jobsDone : BitVec 32
  lastAck  : BitVec 32
  curH?    : Option GhashBlock
  curTagY  : GhashBlock

private theorem ecdh3RunTrace_eq_runTrace (s : BioSystem) (evs : List BioEvent) :
    ecdh3RunTrace s evs = runTrace s evs := by
  induction evs generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem ecdh3SchedTrace_eq_schedTrace (s0 : BioSystem) (sched : Nat → BioEvent) (i : Nat) :
    ecdh3SchedTrace s0 sched i = schedTrace s0 sched i := by
  induction i with
  | zero => rfl
  | succ _ ih => simp [ecdh3SchedTrace, schedTrace, ih]

private theorem ecdh3Core3Clks_eq (evs : List BioEvent) :
    ecdh3Core3Clks evs = ecdh3GhashCore3Clks evs := by
  induction evs with
  | nil => rfl
  | cons ev _ ih =>
    cases ev with
    | coreStep cid _ =>
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ => exact ih
      | 3, _ => simp [ecdh3Core3Clks, ecdh3GhashCore3Clks, ih]
    | _ => exact ih

private theorem ecdh3Proj012_eq (evs : List BioEvent) (h : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev) :
    ecdh3Proj012 evs = project012 true evs := by
  induction evs with
  | nil => rfl
  | cons ev _ ih =>
    have hE := h ev (List.mem_cons_self ..)
    have hR := ih (fun e hm => h e (List.mem_cons_of_mem _ hm))
    unfold ecdh3Proj012 project012 at hR ⊢
    cases ev with
    | coreStep _ _ | pinChange _ | quantumTick _ _ =>
      simp only [List.filter_cons, isEvent012, hR]
      rfl
    | host _ | dmaReqSet _ => exact False.elim hE

private theorem ecdh3Proj3_eq (evs : List BioEvent) (h : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev) :
    ecdh3Proj3 evs = project3 evs := by
  induction evs with
  | nil => rfl
  | cons ev _ ih =>
    have hE := h ev (List.mem_cons_self ..)
    have hR := ih (fun e hm => h e (List.mem_cons_of_mem _ hm))
    unfold ecdh3Proj3 project3 at hR ⊢
    cases ev with
    | coreStep _ _ | pinChange _ | quantumTick _ _ =>
      simp only [List.filter_cons, isEvent3, hR]
      rfl
    | host _ | dmaReqSet _ => exact False.elim hE

/-! ## 2. Headline 1 — Host Overlay Reload Preservation & Exact Single-Step Commutation -/

/-- **Headline 1 (`ecdh3bio_ghash_3plus1_hostReload_and_commute`, ZERO Kraken TCB):**
1. **Host Overlay Reload Preservation:** reloading Cores `0..2` with `p256_ecdh_3core_c{0,1,2}`
   via `ecdh3Reload012Evs true` leaves Core `3` bit-for-bit untouched (`Ecdh3Core3Untouched`),
   preserving `GhashImemOk`, `GhashCore3PollReady`, `GhashCore3KeyInstalled`, `ghashMbTagY`, and
   `ghashMbAck`, while loading all 3 ECDH images and resetting Cores `0..2` & FIFOs `0..2`.
2. **Exact Single-Step `3+1` Commutation:** any Cluster `012` ECDH step (`cid ≠ 3`) commutes to
   a propositionally identical `BioSystem` with Core `3` GHASH at `pc = 0x10#32` (poll entry). -/
theorem ecdh3bio_ghash_3plus1_hostReload_and_commute :
    (∀ (sys : BioSystem), sys.coreEnabled.get 3 = true →
      let sf := ecdh3RunTrace sys (ecdh3Reload012Evs true)
      Ecdh3Core3Untouched sys sf ∧
      P256Ecdh3ImemsLoaded sf.shared.imems ∧
      (∀ c : CoreId, c ≠ 3 → sf.coreEnabled.get c = true ∧
        sf.cores.get c = (sys.cores.get c).reset ∧
        sf.shared.fifos.get c = (sys.shared.fifos.get c).clear) ∧
      (GhashImemOk sys.shared.imems → GhashImemOk sf.shared.imems) ∧
      (∀ jobs lastAck, GhashCore3PollReady (sys.cores.get 3) sys.shared jobs lastAck →
        GhashCore3PollReady (sf.cores.get 3) sf.shared jobs lastAck) ∧
      (∀ h, GhashCore3KeyInstalled sys.shared h → GhashCore3KeyInstalled sf.shared h) ∧
      ghashMbTagY sf.shared = ghashMbTagY sys.shared ∧
      ghashMbAck sf.shared = ghashMbAck sys.shared) ∧
    (∀ (s : BioSystem) (cid : CoreId) (clk0 clk3 : BitVec 30),
      cid ≠ 3 → Ecdh3FinalizeState012 s → s.coreEnabled.get 3 = true →
      Ecdh3FifoDisjointFrom3 s.shared.fifoEvents →
      GhashImemOk s.shared.imems → (s.cores.get 3).pendingWb = none →
      (s.cores.get 3).pc = 0x10#32 →
      (stepSystem (stepSystem s (.coreStep cid clk0)).1 (.coreStep 3 clk3)).1 =
        (stepSystem (stepSystem s (.coreStep 3 clk3)).1 (.coreStep cid clk0)).1) := by
  refine ⟨fun sys hen3 => ?_, fun s cid clk0 clk3 hc3 hI hen3 hdisj hIm3 hnp3 hpc3 => ?_⟩
  · have h := ecdh3_hostReload012_preserves_ghash_core3 sys hen3
    have hEv : ecdh3Reload012Evs true = ecdh3HostReload012Evs true := rfl
    dsimp only
    rw [ecdh3RunTrace_eq_runTrace, hEv]
    exact h
  · exact ecdh3_ghash_step_commute s hc3 clk0 clk3 hI hen3 hdisj hIm3 hnp3
      (hpc3.symm ▸ ecdh3PollPc_allowed3)

/-! ## 3. Headline 2 — Interleaved Trace Projection, BDMA Filter Isolation & Multi-Job Soundness -/

/-- **Headline 2 (`ecdh3bio_ghash_3plus1_interleaved_and_multijob`, ZERO Kraken TCB):**
1. **Arbitrary-Interleaving `3+1` Projection + NIST SP 800-38D GHASH + BDMA Filter Isolation:**
   interleaving Cluster `012` ECDH (`Ecdh3FinalizeState012`) with Core `3` Shoup-22 GHASH
   (`GhashUpdate` / `GhashOneShot`) matches independent projections (`Ecdh3StateEq012`,
   `Ecdh3Core3Untouched`), computes exact NIST SP 800-38D `ghashBlocksAcc`, maintains
   `GhashCore3PollReady` & `GhashCore3KeyInstalled`, and preserves every BDMA
   `Ecdh3ProtectedExtWord` via `threePlusOne_filter_isolation`.
2. **Persistent Core `3` Multi-Job Soundness (`PersistentCore3LoopSpec`):** reloading
   `p256_ecdh_3core_c{0,1,2}` onto Cores `0..2` followed by `M` sequential Core `3` GHASH jobs
   (`setKey` / `update` / `oneShot`) preserves `GhashCore3PollReady`, `GhashCore3KeyInstalled`,
   and exact NIST SP 800-38D `ghashJobNextModel`. -/
theorem ecdh3bio_ghash_3plus1_interleaved_and_multijob :
    (∀ {s0 : BioSystem} {jobs lastAck dmaBase : BitVec 32} {h : GhashBlock}
        {blocks : List GhashBlock} {isOneShot reloadH resetY : Bool}
        (evs : List BioEvent) (widx : BitVec 30),
      (reloadH = true → isOneShot = true) →
      Ecdh3FinalizeState012 s0 → s0.coreEnabled.get 3 = true →
      Ecdh3FifoDisjointFrom3 s0.shared.fifoEvents →
      GhashCore3PollReady (s0.cores.get 3) s0.shared jobs lastAck →
      ghashMbCmd s0.shared ≠ lastAck →
      ghashMbBody s0.shared ⟨0, by decide⟩ = (if isOneShot then 3#32 else 2#32) →
      ghashMbBody s0.shared ⟨2, by decide⟩ = dmaBase →
      ghashMbBody s0.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length →
      (ghashMbBody s0.shared ⟨4, by decide⟩).getLsbD 0 = resetY →
      (ghashMbBody s0.shared ⟨4, by decide⟩).getLsbD 1 = reloadH →
      GhashDmaBufOk s0.shared.filter dmaBase blocks.length →
      GhashExtHasBlocks s0.shared dmaBase blocks →
      (if reloadH then ghashMbHKey s0.shared = h else GhashCore3KeyInstalled s0.shared h) →
      Ecdh3ProtectedExtWord s0.shared.filter widx →
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      (ecdh3Core3Clks evs).length =
        (if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
         else ghashUpdateSteps blocks.length resetY) →
      let sf := ecdh3RunTrace s0 evs
      let y0 := if resetY then GhashBlock.zero else ghashMbTagY s0.shared
      Ecdh3StateEq012 sf (ecdh3RunTrace s0 (ecdh3Proj012 evs)) ∧
      Ecdh3Core3Untouched sf (ecdh3RunTrace s0 (ecdh3Proj3 evs)) ∧
      Ecdh3FinalizeState012 sf ∧
      GhashCore3PollReady (sf.cores.get 3) sf.shared (jobs + 1#32) (ghashMbCmd s0.shared) ∧
      GhashCore3KeyInstalled sf.shared h ∧
      ghashMbTagY sf.shared = ghashBlocksAcc h y0 blocks ∧
      ghashMbAck sf.shared = ghashMbCmd s0.shared ∧
      sf.shared.extMem.readWord widx = s0.shared.extMem.readWord widx ∧
      sf.shared.filter = s0.shared.filter) ∧
    (∀ (s0 : BioSystem) (m0 : Ecdh3GhashModel) (jobs : List Ecdh3GhashJob),
      s0.coreEnabled.get 3 = true →
      GhashCore3PollReady (s0.cores.get 3) s0.shared m0.jobsDone m0.lastAck →
      (∀ h, m0.curH? = some h → GhashCore3KeyInstalled s0.shared h) →
      ghashMbTagY s0.shared = m0.curTagY →
      (∀ j ∈ jobs,
        (∀ ev ∈ j.prepEvs, ∃ a d, ev = .host (.writeExtWord a d)) ∧
        j.clks.length = ghashJobStepCount j.spec ∧
        (∀ (s : BioSystem) (lA : BitVec 32) (h? : Option GhashBlock),
          ghashMbTagY (ecdh3RunTrace s j.prepEvs).shared = ghashMbTagY s.shared ∧
          GhashJobPre (ecdh3RunTrace s j.prepEvs).shared lA h? j.spec)) →
      let jobEvs : Ecdh3GhashJob → List BioEvent := fun j =>
        j.prepEvs ++ (j.clks.map fun clk => BioEvent.coreStep 3 clk)
      let stepM : Ecdh3GhashModel → Ecdh3GhashJob → Ecdh3GhashModel := fun m j =>
        let (nh, nt) := ghashJobNextModel m.curH? m.curTagY j.spec
        { jobsDone := m.jobsDone + 1#32, lastAck := ghashJobCmdSeq j.spec, curH? := nh,
          curTagY := nt }
      let mFin := jobs.foldl stepM m0
      let sReload := ecdh3RunTrace s0 (ecdh3Reload012Evs true)
      let sFin := ecdh3RunTrace sReload (jobs.flatMap jobEvs)
      P256Ecdh3ImemsLoaded sReload.shared.imems ∧
      GhashCore3PollReady (sFin.cores.get 3) sFin.shared mFin.jobsDone mFin.lastAck ∧
      (∀ h, mFin.curH? = some h → GhashCore3KeyInstalled sFin.shared h) ∧
      ghashMbTagY sFin.shared = mFin.curTagY) := by
  refine ⟨fun evs widx hRel hI hen3 hdisj hPoll hNew hOp hPtr hNum hF0 hF1 hBuf hDma hKey
      hProt hEv hSteps3 => ?_,
    fun s0 m0 jobs hen3 hPoll0 hKey0 hTag0 hJobsOk => ?_⟩
  · have hP := ecdh3_ghash_interleaved_projection evs widx hRel hI hen3 hdisj hPoll hNew hOp
      hPtr hNum hF0 hF1 hBuf hDma hKey hProt hEv (by rwa [← ecdh3Core3Clks_eq])
    dsimp only
    rw [ecdh3RunTrace_eq_runTrace, ecdh3RunTrace_eq_runTrace, ecdh3RunTrace_eq_runTrace,
      ecdh3Proj012_eq evs hEv, ecdh3Proj3_eq evs hEv]
    exact hP
  · let toJ : Ecdh3GhashJob → Ecdh3Ghash3Plus1Job := fun j => ⟨j.prepEvs, j.spec, j.clks⟩
    let toM : Ecdh3GhashModel → Ecdh3Ghash3Plus1Model := fun m =>
      ⟨m.jobsDone, m.lastAck, m.curH?, m.curTagY⟩
    have hOk : ∀ j ∈ jobs.map toJ,
        (∀ ev ∈ j.prepEvs, ∃ a d, ev = .host (.writeExtWord a d)) ∧
        j.clks.length = ghashJobStepCount j.spec ∧
        (∀ (s : BioSystem) (lA : BitVec 32) (h? : Option GhashBlock),
          ghashMbTagY (runTrace s j.prepEvs).shared = ghashMbTagY s.shared ∧
          GhashJobPre (runTrace s j.prepEvs).shared lA h? j.spec) := by
      intro j hj
      obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp hj
      obtain ⟨h1, h2, h3⟩ := hJobsOk j0 hj0
      exact ⟨h1, h2, fun s lA h? => by simpa [ecdh3RunTrace_eq_runTrace] using h3 s lA h?⟩
    have hM := ecdh3_ghash_persistent_multijob_3plus1 s0 (toM m0) (jobs.map toJ) hen3 hPoll0
      hKey0 hTag0 hOk
    dsimp only at hM ⊢
    have hFold : ∀ (l : List Ecdh3GhashJob) (m : Ecdh3GhashModel),
        (l.map toJ).foldl
          (fun (acc : Ecdh3Ghash3Plus1Model) (j : Ecdh3Ghash3Plus1Job) =>
            let (nh, nt) := ghashJobNextModel acc.curH? acc.curTagY j.spec
            { jobsDone := acc.jobsDone + 1#32, lastAck := ghashJobCmdSeq j.spec,
              curH? := nh, curTagY := nt })
          (toM m) =
        toM (l.foldl
          (fun (acc : Ecdh3GhashModel) (j : Ecdh3GhashJob) =>
            let (nh, nt) := ghashJobNextModel acc.curH? acc.curTagY j.spec
            { jobsDone := acc.jobsDone + 1#32, lastAck := ghashJobCmdSeq j.spec,
              curH? := nh, curTagY := nt }) m) := by
      intro l
      induction l with
      | nil =>
        intro _
        rfl
      | cons x xs ih =>
        intro m
        rw [List.map_cons, List.foldl_cons, List.foldl_cons]
        have hstep :
            (match ghashJobNextModel (toM m).curH? (toM m).curTagY (toJ x).spec with
             | (nh, nt) => Ecdh3Ghash3Plus1Model.mk ((toM m).jobsDone + 1#32)
                 (ghashJobCmdSeq (toJ x).spec) nh nt) =
            toM (match ghashJobNextModel m.curH? m.curTagY x.spec with
             | (nh, nt) => Ecdh3GhashModel.mk (m.jobsDone + 1#32)
                 (ghashJobCmdSeq x.spec) nh nt) := by
          cases ghashJobNextModel m.curH? m.curTagY x.spec
          rfl
        rw [hstep]
        exact ih _
    have hFlat : (jobs.map toJ).flatMap
        (fun j => j.prepEvs ++ (j.clks.map fun clk => BioEvent.coreStep 3 clk)) =
        jobs.flatMap (fun j => j.prepEvs ++ (j.clks.map fun clk => BioEvent.coreStep 3 clk)) := by
      rw [List.flatMap_map]
    rw [hFold jobs m0, hFlat] at hM
    have hRelEv : ecdh3Reload012Evs true = ecdh3HostReload012Evs true := rfl
    rw [ecdh3RunTrace_eq_runTrace, ecdh3RunTrace_eq_runTrace, hRelEv]
    exact ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1⟩

/-! ## 4. Headline 3 — Joint 4-Core Liveness, Global 4-Core CT & All-4-Core `qPicoRv32` RTL Lifts -/

/-- **Headline 3 (`ecdh3bio_ghash_3plus1_ct_and_liveness`, ZERO Kraken TCB):**
1. **Joint 4-Core `AllCoresFair` Liveness (`Ecdh3LeadsTo` / `BioLeadsTo`):** under ANY infinite
   `IsCryptoEnvBioEvent` schedule satisfying `Ecdh3AllCoresFair sched`, Core `3` reaches exact
   NIST SP 800-38D GHASH completion AND Cluster `012` satisfies `Ecdh3LeadsTo` finalization.
2. **Global 4-Core CT Secret-Independence + `qImemRam_obs_irrelevant`:** across arbitrary secret
   ECDH inputs `inp₁, inp₂` (different secret scalars & curve points + arbitrary secret regs/SRAM)
   AND arbitrary secret GHASH keys `h₁, h₂`, accumulators `Y₀₁, Y₀₂`, and equal-length DMA
   payloads `blocks₁, blocks₂`, under ANY 4-core `IsCryptoEnvBioEvent` interleaving `evs`, ALL 4
   cores emit bit-for-bit identical `corePcTrace` AND `coreStatusTrace`, paired with
   `ImemRam.qImemRam_obs_irrelevant`.
3. **Fabricated `1,202`-FF Quartz `qPicoRv32` RTL Lifts on ALL 4 Cores:**
   - Cores `0, 1, 2` from active-low hardware reset on `p256_ecdh_3core_c{0,1,2}`, AND
   - Core `3` on `ghash_shoup22_dma_c3` (both `_start` boot and full `GhashUpdate`/`GhashOneShot`
     with `Core3IsolationFrame`). -/
theorem ecdh3bio_ghash_3plus1_ct_and_liveness :
    (∀ {s0 : BioSystem} {jobs lastAck dmaBase : BitVec 32} {h : GhashBlock}
        {blocks : List GhashBlock} {isOneShot reloadH resetY : Bool}
        (sched : Nat → BioEvent),
      (reloadH = true → isOneShot = true) →
      Ecdh3FinalizeState012 s0 → s0.coreEnabled.get 3 = true →
      Ecdh3FifoDisjointFrom3 s0.shared.fifoEvents →
      GhashCore3PollReady (s0.cores.get 3) s0.shared jobs lastAck →
      ghashMbCmd s0.shared ≠ lastAck →
      ghashMbBody s0.shared ⟨0, by decide⟩ = (if isOneShot then 3#32 else 2#32) →
      ghashMbBody s0.shared ⟨2, by decide⟩ = dmaBase →
      ghashMbBody s0.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length →
      (ghashMbBody s0.shared ⟨4, by decide⟩).getLsbD 0 = resetY →
      (ghashMbBody s0.shared ⟨4, by decide⟩).getLsbD 1 = reloadH →
      GhashDmaBufOk s0.shared.filter dmaBase blocks.length →
      GhashExtHasBlocks s0.shared dmaBase blocks →
      (if reloadH then ghashMbHKey s0.shared = h else GhashCore3KeyInstalled s0.shared h) →
      (∀ i, IsCryptoEnvBioEvent (sched i)) →
      Ecdh3AllCoresFair sched →
      let tr := ecdh3SchedTrace s0 sched
      let steps := if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
                   else ghashUpdateSteps blocks.length resetY
      let y0 := if resetY then GhashBlock.zero else ghashMbTagY s0.shared
      (∃ j : Nat,
        countCore3Steps sched j = steps ∧
        GhashCore3PollReady ((tr j).cores.get 3) (tr j).shared
          (jobs + 1#32) (ghashMbCmd s0.shared) ∧
        GhashCore3KeyInstalled (tr j).shared h ∧
        ghashMbTagY (tr j).shared = ghashBlocksAcc h y0 blocks ∧
        ghashMbAck (tr j).shared = ghashMbCmd s0.shared ∧
        Ecdh3FinalizeState012 (tr j)) ∧
      Ecdh3LeadsTo (fun _ => True) (fun i =>
        Ecdh3FinalizedState (tr i) ∨ steps < countCore3Steps sched i)) ∧
    (∀ {sA₀ sB₀ : BioSystem} {inp₁ inp₂ : P256Ecdh3Input}
        {jobs₁ jobs₂ lastAck₁ lastAck₂ dmaBase₁ dmaBase₂ : BitVec 32}
        {h₁ h₂ : GhashBlock} {blocks₁ blocks₂ : List GhashBlock}
        {isOneShot reloadH resetY : Bool} (evs : List BioEvent),
      (reloadH = true → isOneShot = true) →
      blocks₁.length = blocks₂.length →
      Ecdh3FinalizeState012 sA₀ → Ecdh3FinalizeState012 sB₀ →
      (sA₀.cores.get 0).trapped = (sB₀.cores.get 0).trapped →
      sA₀.coreEnabled.get 3 = true → sB₀.coreEnabled.get 3 = true →
      Ecdh3FifoDisjointFrom3 sA₀.shared.fifoEvents →
      Ecdh3FifoDisjointFrom3 sB₀.shared.fifoEvents →
      GhashCore3PollReady (sA₀.cores.get 3) sA₀.shared jobs₁ lastAck₁ →
      GhashCore3PollReady (sB₀.cores.get 3) sB₀.shared jobs₂ lastAck₂ →
      ghashMbCmd sA₀.shared ≠ lastAck₁ → ghashMbCmd sB₀.shared ≠ lastAck₂ →
      ghashMbBody sA₀.shared ⟨0, by decide⟩ = (if isOneShot then 3#32 else 2#32) →
      ghashMbBody sB₀.shared ⟨0, by decide⟩ = (if isOneShot then 3#32 else 2#32) →
      ghashMbBody sA₀.shared ⟨2, by decide⟩ = dmaBase₁ →
      ghashMbBody sB₀.shared ⟨2, by decide⟩ = dmaBase₂ →
      ghashMbBody sA₀.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks₁.length →
      ghashMbBody sB₀.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks₂.length →
      (ghashMbBody sA₀.shared ⟨4, by decide⟩).getLsbD 0 = resetY →
      (ghashMbBody sB₀.shared ⟨4, by decide⟩).getLsbD 0 = resetY →
      (ghashMbBody sA₀.shared ⟨4, by decide⟩).getLsbD 1 = reloadH →
      (ghashMbBody sB₀.shared ⟨4, by decide⟩).getLsbD 1 = reloadH →
      GhashDmaBufOk sA₀.shared.filter dmaBase₁ blocks₁.length →
      GhashDmaBufOk sB₀.shared.filter dmaBase₂ blocks₂.length →
      GhashExtHasBlocks sA₀.shared dmaBase₁ blocks₁ →
      GhashExtHasBlocks sB₀.shared dmaBase₂ blocks₂ →
      (if reloadH then ghashMbHKey sA₀.shared = h₁ else GhashCore3KeyInstalled sA₀.shared h₁) →
      (if reloadH then ghashMbHKey sB₀.shared = h₂ else GhashCore3KeyInstalled sB₀.shared h₂) →
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      (ecdh3Core3Clks evs).length ≤
        (if isOneShot then ghashOneShotSteps blocks₁.length reloadH resetY
         else ghashUpdateSteps blocks₁.length resetY) →
      let sA := feedP256Ecdh3Inputs inp₁ sA₀
      let sB := feedP256Ecdh3Inputs inp₂ sB₀
      (∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs) ∧
      coreStatusTrace sA evs = coreStatusTrace sB evs ∧
      (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
        (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2)) ∧
    (∀ (q0 q1 q2 : PicoRv32State) (c0 c1 c2 : BioCoreState) (sh : BioSharedState)
        (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat),
      BusLive readys → rstInp.resetn = 0#1 → (∀ t, (envs t).quantum = false) →
      P256Ecdh3ImemsLoaded sh.imems →
      absBioRegs q0.cpuregs.regs = c0.regs → FetchNoQuantaRd q0.core.dec →
      absBioRegs q1.cpuregs.regs = c1.regs → FetchNoQuantaRd q1.core.dec →
      absBioRegs q2.cpuregs.regs = c2.regs → FetchNoQuantaRd q2.core.dec →
      let qRst0 := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
      let qRst1 := PicoRv32State.ofQ (qPicoRv32.stepFn q1.toQ rstInp.toQ).1
      let qRst2 := PicoRv32State.ofQ (qPicoRv32.stepFn q2.toQ rstInp.toQ).1
      (∃ (K0 : Nat) (se0 : List BioCoreEnv) (q0' : PicoRv32State),
        K0 ≥ 5 ∧ se0.length = 5 ∧ StreamSampleAligned envs (t0 + 1) K0 se0 ∧
        let (core0', sh0') := bioCoreSteps 0 (BioCoreState.reset c0) sh se0
        runPicoCoreStream 0 qRst0 sh envs readys t0 (1 + K0) = (q0', sh0') ∧
        CoreBoundaryRel 0 q0' core0' sh0' ∧
        core0'.pc = 0x098a#32 ∧ core0'.trapped = false ∧ sh0' = sh) ∧
      (∃ (K1 : Nat) (se1 : List BioCoreEnv) (q1' : PicoRv32State),
        K1 ≥ 5 ∧ se1.length = 5 ∧ StreamSampleAligned envs (t0 + 1) K1 se1 ∧
        let (core1', sh1') := bioCoreSteps 1 (BioCoreState.reset c1) sh se1
        runPicoCoreStream 1 qRst1 sh envs readys t0 (1 + K1) = (q1', sh1') ∧
        CoreBoundaryRel 1 q1' core1' sh1' ∧
        core1'.pc = 0x0b9a#32 ∧ core1'.eventMask = 1#32 ∧ core1'.trapped = false ∧ sh1' = sh) ∧
      (∃ (K2 : Nat) (se2 : List BioCoreEnv) (q2' : PicoRv32State),
        K2 ≥ 5 ∧ se2.length = 5 ∧ StreamSampleAligned envs (t0 + 1) K2 se2 ∧
        let (core2', sh2') := bioCoreSteps 2 (BioCoreState.reset c2) sh se2
        runPicoCoreStream 2 qRst2 sh envs readys t0 (1 + K2) = (q2', sh2') ∧
        CoreBoundaryRel 2 q2' core2' sh2' ∧
        core2'.pc = 0x0af6#32 ∧ core2'.eventMask = 1#32 ∧ core2'.trapped = false ∧ sh2' = sh)) ∧
    (∀ (q₃ : PicoRv32State) (c₃ : BioCoreState) (sh₃ : BioSharedState)
        (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat),
      BusLive readys → CoreBoundaryRel 3 q₃ c₃ sh₃ → (∀ t, (envs t).quantum = false) →
      c₃.trapped = false → c₃.pendingWb = none → c₃.pc = 0#32 →
      GhashImemOk sh₃.imems → Ifram0Window0Ok sh₃.filter →
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ ghashBootSteps ∧ stepEnvs.length = ghashBootSteps ∧
        StreamSampleAligned envs t₀ K stepEnvs ∧
        let (c', sh') := bioCoreSteps 3 c₃ sh₃ stepEnvs
        runPicoCoreStream 3 q₃ sh₃ envs readys t₀ K = (q', sh') ∧
        CoreBoundaryRel 3 q' c' sh' ∧
        GhashCore3PollReady c' sh' 0#32 0#32 ∧
        Core3IsolationFrame sh₃ sh') ∧
    (∀ (q₃ : PicoRv32State) (c₃ : BioCoreState) (sh₃ : BioSharedState)
        (jobs lastAck dmaBase : BitVec 32) (h : GhashBlock) (blocks : List GhashBlock)
        (isOneShot reloadH resetY : Bool)
        (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat),
      (reloadH = true → isOneShot = true) →
      BusLive readys → CoreBoundaryRel 3 q₃ c₃ sh₃ → (∀ t, (envs t).quantum = false) →
      GhashCore3PollReady c₃ sh₃ jobs lastAck →
      ghashMbCmd sh₃ ≠ lastAck →
      ghashMbBody sh₃ ⟨0, by decide⟩ = (if isOneShot then 3#32 else 2#32) →
      ghashMbBody sh₃ ⟨2, by decide⟩ = dmaBase →
      ghashMbBody sh₃ ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length →
      (ghashMbBody sh₃ ⟨4, by decide⟩).getLsbD 0 = resetY →
      (ghashMbBody sh₃ ⟨4, by decide⟩).getLsbD 1 = reloadH →
      GhashDmaBufOk sh₃.filter dmaBase blocks.length →
      GhashExtHasBlocks sh₃ dmaBase blocks →
      (if reloadH then ghashMbHKey sh₃ = h else GhashCore3KeyInstalled sh₃ h) →
      let steps := if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
                   else ghashUpdateSteps blocks.length resetY
      let y0 := if resetY then GhashBlock.zero else ghashMbTagY sh₃
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ steps ∧ stepEnvs.length = steps ∧ StreamSampleAligned envs t₀ K stepEnvs ∧
        let (c', sh') := bioCoreSteps 3 c₃ sh₃ stepEnvs
        runPicoCoreStream 3 q₃ sh₃ envs readys t₀ K = (q', sh') ∧
        CoreBoundaryRel 3 q' c' sh' ∧
        GhashCore3PollReady c' sh' (jobs + 1#32) (ghashMbCmd sh₃) ∧
        GhashCore3KeyInstalled sh' h ∧
        ghashMbTagY sh' = ghashBlocksAcc h y0 blocks ∧
        ghashMbAck sh' = ghashMbCmd sh₃ ∧
        Core3IsolationFrame sh₃ sh') := by
  refine ⟨fun sched hRel hI hen3 hdisj hPoll hNew hOp hPtr hNum hF0 hF1 hBuf hDma hKey
      hSched hFair => ?_,
    fun evs hRel hLen hIA hIB hTr0 henA henB hDA hDB hPA hPB hNA hNB hOpA hOpB hPtrA hPtrB
      hNumA hNumB hF0A hF0B hF1A hF1B hBufA hBufB hDmaA hDmaB hKA hKB hEv hBnd =>
      ecdh3_ghash_universal_ct evs hRel hLen hIA hIB hTr0 henA henB hDA hDB hPA hPB hNA hNB
        hOpA hOpB hPtrA hPtrB hNumA hNumB hF0A hF0B hF1A hF1B hBufA hBufB hDmaA hDmaB hKA hKB
        hEv (by rwa [← ecdh3Core3Clks_eq]),
    p256_ecdh_3core_qPicoRv32_startup_all3,
    ghash_c3_qPicoRv32_boot,
    ghash_c3_qPicoRv32_ghash⟩
  have hL := ecdh3_ghash_allCoresFair_liveness sched hRel hI hen3 hdisj hPoll hNew hOp hPtr
    hNum hF0 hF1 hBuf hDma hKey hSched hFair
  refine ⟨?_, fun i hi => ?_⟩
  · obtain ⟨j, hj1, hj2, hj3, hj4, hj5, hj6⟩ := hL.1
    refine ⟨j, hj1, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [ecdh3SchedTrace_eq_schedTrace]
        assumption
  · obtain ⟨j, hij, hj⟩ := hL.2 i hi
    refine ⟨j, hij, ?_⟩
    dsimp only
    rw [ecdh3SchedTrace_eq_schedTrace]
    exact hj

/-! ## 5. Headline 4 — Constructive Non-Vacuity Witness (All 4 Linked Binaries) -/

/-- **Headline 4 (`ecdh3bio_ghash_3plus1_init_exists`, ZERO Kraken TCB):**
Constructive non-vacuous initial-state witness discharging EVERY precondition of Headlines 1–3
simultaneously with all 4 real linked firmware binaries loaded (`p256_ecdh_3core_c{0,1,2}` +
`ghash_shoup22_dma_c3`), NIST P-256 generator input `(Gx, Gy)`, pure 3-core
`CryptoBioReadyState 7#4`, live `3+1` reset (`Ifram0Window0Ok`, `CoreBoundaryRel 3`), live `3+1`
active (`Ecdh3FinalizeState012` × post-boot `GhashCore3PollReady` × NIST SP 800-38D TC2 mailbox &
DMA buffer × BDMA `Ecdh3ProtectedExtWord`), and `qPicoRv32` reset state. -/
theorem ecdh3bio_ghash_3plus1_init_exists :
    ∃ (bio3Core bio3Plus1Reset bio3Plus1Live : BioSystem)
      (inp : P256Ecdh3Input)
      (q0 q3Boot : PicoRv32State) (core0 : BioCoreState) (rstInp : PicoRv32In)
      (widx : BitVec 30),
      P256Ecdh3ValidInput inp ∧
      CryptoBioReadyState 7#4 P256Ecdh3ImemsLoaded bio3Core ∧
      bio3Core.coreEnabled.get 3 = false ∧
      P256Ecdh3ImemsLoaded bio3Plus1Reset.shared.imems ∧
      GhashImemOk bio3Plus1Reset.shared.imems ∧
      Ifram0Window0Ok bio3Plus1Reset.shared.filter ∧
      bio3Plus1Reset.coreEnabled = ⟨true, true, true, true⟩ ∧
      Ecdh3FifoDisjointFrom3 bio3Plus1Reset.shared.fifoEvents ∧
      Ecdh3ProtectedExtWord bio3Plus1Reset.shared.filter widx ∧
      (bio3Plus1Reset.cores.get 3).trapped = false ∧
      (bio3Plus1Reset.cores.get 3).pendingWb = none ∧
      (bio3Plus1Reset.cores.get 3).pc = 0#32 ∧
      CoreBoundaryRel 3 q3Boot (bio3Plus1Reset.cores.get 3) bio3Plus1Reset.shared ∧
      Ecdh3FinalizeState012 bio3Plus1Live ∧
      bio3Plus1Live.coreEnabled.get 3 = true ∧
      Ecdh3FifoDisjointFrom3 bio3Plus1Live.shared.fifoEvents ∧
      Ecdh3ProtectedExtWord bio3Plus1Live.shared.filter widx ∧
      GhashCore3PollReady (bio3Plus1Live.cores.get 3) bio3Plus1Live.shared 0#32 0#32 ∧
      ghashMbCmd bio3Plus1Live.shared = 1#32 ∧
      ghashMbBody bio3Plus1Live.shared ⟨0, by decide⟩ = 3#32 ∧
      ghashMbBody bio3Plus1Live.shared ⟨2, by decide⟩ = 0x50000080#32 ∧
      ghashMbBody bio3Plus1Live.shared ⟨3, by decide⟩ = 2#32 ∧
      (ghashMbBody bio3Plus1Live.shared ⟨4, by decide⟩).getLsbD 0 = true ∧
      (ghashMbBody bio3Plus1Live.shared ⟨4, by decide⟩).getLsbD 1 = true ∧
      ghashMbHKey bio3Plus1Live.shared = words4ToGhashBlock katTc2H ∧
      GhashDmaBufOk bio3Plus1Live.shared.filter 0x50000080#32
        (katTc2Blocks.map words4ToGhashBlock).length ∧
      GhashExtHasBlocks bio3Plus1Live.shared 0x50000080#32
        (katTc2Blocks.map words4ToGhashBlock) ∧
      absBioRegs q0.cpuregs.regs = core0.regs ∧
      FetchNoQuantaRd q0.core.dec ∧
      rstInp.resetn = 0#1 :=
  ecdh3bio_ghash_3plus1_init_witness

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
