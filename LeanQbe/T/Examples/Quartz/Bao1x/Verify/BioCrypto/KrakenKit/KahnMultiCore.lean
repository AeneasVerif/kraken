/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SeqCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Generic N-Core Kahn Process Network Composer (`KrakenKit.KahnMultiCore`)

Zero-Kraken-TCB multi-core Kahn Process Network composition layer for 1-, 3-, and 4-core
Baochip-1x BIO crypto topologies, lowering `SeqCore.CoreIoExec` proofs directly into
`MultiCoreKahn.mkMultiCoreBioContract`, `Safely`, `LiveRank`, timing-only CT (with
`ImemRam.qImemRam_obs_irrelevant` for `O(1)` private-SRAM indexing), and fabricated `1,202`-FF
`qPicoRv32` per-core refinement:

1. **`CoreIoExec` → `MultiCoreWaveStep` & `corePcTrace` Erasure:** lifts per-core `CoreIoExec`
   spans to `.coreStep`-only `MultiCoreWaveStep`s, proving exact `corePcTrace` equality across
   secret inputs (erasing `CTByteSem` / `CtProfile.bao1x` at the boundary).
2. **N-Core Topologies (`1`, `3`, `4` Cores) & SPSC FIFO Rings (Depth `≤ 8`):** permanent
   unidirectional SPSC rings (`p256_ecdh_3core`: 1 startup `mv x28`, 0 `mv x29`) and multi-phase
   SPSC FIFO batch push/pop laws.
3. **Totally-Ordered Daisy-Chain Events (`ev0..ev5`, `priority_demux`-Race-Free):** `x27` mask
   reload, pre-set blocking stutter safety, staggered `mv x28` wakeups, and `mv x29` bit clear
   restoring disjoint event masks.
4. **Composable `KahnWavePlan` & `KahnMultiCoreSpec` → `mkMultiCoreBioContract` + `qPicoRv32`:**
   one-shot lowering to zero-Kraken-TCB `BioCryptoOpContract`, `Safely`, `LiveRank`, timing-only
   CT + `qImemRam_obs_irrelevant`, and per-core `1,202`-FF `qPicoRv32` lift.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. `CoreIoExec` → `MultiCoreWaveStep` & `corePcTrace` Erasure (Zero Kraken) -/

/-- All 4 BIO cores have identical architectural PCs in `s₁` and `s₂`. -/
def AllCorePcsEq (s₁ s₂ : BioSystem) : Prop :=
  ∀ cid : CoreId, (s₁.cores.get cid).pc = (s₂.cores.get cid).pc

theorem AllCorePcsEq.refl (s : BioSystem) : AllCorePcsEq s s := fun _ => rfl

theorem AllCorePcsEq.trans {s₁ s₂ s₃ : BioSystem}
    (h₁ : AllCorePcsEq s₁ s₂) (h₂ : AllCorePcsEq s₂ s₃) : AllCorePcsEq s₁ s₃ :=
  fun cid => (h₁ cid).trans (h₂ cid)

/-- Lift any per-core `CoreIoExec` on enabled core `cid` directly to a `.coreStep`-only
`MultiCoreWaveStep` on `BioSystem`. -/
noncomputable def coreIoExec_to_waveStep {cid : CoreId} {sys : BioSystem}
    {clks : List (BitVec 30)} {c₁ : BioCoreState} {sh₁ : BioSharedState}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (hen : sys.coreEnabled.get cid = true)
    (h : CoreIoExec cid (sys.cores.get cid) sys.shared clks c₁ sh₁ ops pcs) :
    MultiCoreWaveStep sys { sys with cores := sys.cores.set cid c₁, shared := sh₁ } :=
  ⟨clks.map fun clk => .coreStep cid clk,
   fun _ hm =>
     let ⟨clk, _, hEq⟩ := List.mem_map.mp hm
     ⟨cid, clk, hEq.symm⟩,
   by
     have hl := bioSystemSteps_coreRun_lift sys cid clks hen
     rwa [h.run_eq] at hl⟩

/-- Exact self-core PC trace of a `CoreIoExec` wave: `pcs ++ [c₁.pc]`.
Erases `CTByteSem` / `CtProfile.bao1x` leakage projections directly into `BioSystem.corePcTrace`. -/
theorem coreIoExec_corePcTrace_self {cid : CoreId} {sys : BioSystem}
    {clks : List (BitVec 30)} {c₁ : BioCoreState} {sh₁ : BioSharedState}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (hen : sys.coreEnabled.get cid = true)
    (h : CoreIoExec cid (sys.cores.get cid) sys.shared clks c₁ sh₁ ops pcs) :
    corePcTrace cid sys (clks.map fun clk => .coreStep cid clk) = pcs ++ [c₁.pc] := by
  let f : Fin (clks.length + 1) → BitVec 32 := fun i =>
    if hi : i.val < clks.length then pcs[i.val]'(h.pcs_len.symm ▸ hi) else c₁.pc
  have hSelf := corePcTrace_coreRun_self sys cid clks hen f fun k hk => by
    dsimp only [f]
    by_cases hlt : k < clks.length
    · rw [dite_eq_left hlt]
      exact h.pcs_at k hlt
    · rw [dite_eq_right hlt]
      have hke : k = clks.length := by omega
      subst hke
      rw [List.take_length, h.run_eq]
  rw [hSelf]
  apply List.ext_getElem
  · simp [h.pcs_len]
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, f]
    by_cases hlt : i < clks.length
    · rw [dite_eq_left hlt, List.getElem_append_left (h.pcs_len.symm ▸ hlt)]
    · rw [dite_eq_right hlt]
      have hiEq : i = clks.length := by
        simp at hi₁
        omega
      rw [List.getElem_append_right (by
        have := h.pcs_len
        omega)]
      simp [hiEq, h.pcs_len]

/-- Exact other-core PC trace of a `CoreIoExec` wave (`other ≠ cid`): constant replicate. -/
theorem coreIoExec_corePcTrace_other {cid other : CoreId} (hne : other ≠ cid)
    {sys : BioSystem} {clks : List (BitVec 30)}
    (hen : sys.coreEnabled.get cid = true) :
    corePcTrace other sys (clks.map fun clk => .coreStep cid clk) =
      List.replicate (clks.length + 1) (sys.cores.get other).pc :=
  corePcTrace_coreRun_other sys cid other hne clks hen

/-- Two systems with equal initial PCs executing `CoreIoExec` on core `cid` with identical
step count, identical `pcs`, and identical post-PC `c₁.pc = c₂.pc` have identical `corePcTrace`
on ALL 4 cores and preserve `AllCorePcsEq`. -/
theorem coreIoExec_wave_pc_ct {cid : CoreId} {s₁ s₂ : BioSystem}
    {clks : List (BitVec 30)} {c₁ c₂ : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {ops₁ ops₂ : List BioIoOp} {pcs : List (BitVec 32)}
    (hpcs : AllCorePcsEq s₁ s₂)
    (hen₁ : s₁.coreEnabled.get cid = true) (hen₂ : s₂.coreEnabled.get cid = true)
    (h₁ : CoreIoExec cid (s₁.cores.get cid) s₁.shared clks c₁ sh₁ ops₁ pcs)
    (h₂ : CoreIoExec cid (s₂.cores.get cid) s₂.shared clks c₂ sh₂ ops₂ pcs)
    (hPostPc : c₁.pc = c₂.pc) :
    (∀ other : CoreId,
      corePcTrace other s₁ (clks.map fun clk => .coreStep cid clk) =
        corePcTrace other s₂ (clks.map fun clk => .coreStep cid clk)) ∧
    AllCorePcsEq
      { s₁ with cores := s₁.cores.set cid c₁, shared := sh₁ }
      { s₂ with cores := s₂.cores.set cid c₂, shared := sh₂ } := by
  refine ⟨fun other => ?_, fun other => ?_⟩
  · by_cases ho : other = cid
    · subst ho
      rw [coreIoExec_corePcTrace_self hen₁ h₁, coreIoExec_corePcTrace_self hen₂ h₂, hPostPc]
    · rw [coreIoExec_corePcTrace_other ho hen₁, coreIoExec_corePcTrace_other ho hen₂, hpcs other]
  · by_cases ho : other = cid
    · subst ho
      simpa [Vec4.get_set_same] using hPostPc
    · simp only [Vec4.get_set_of_ne _ (Ne.symm ho)]
      exact hpcs other

/-- Compositional `corePcTrace` equality across concatenated `MultiCoreWaveStep`s. -/
theorem wave_pc_ct_trans {s₁ s₁' s₁'' s₂ s₂' s₂'' : BioSystem}
    (w₁ : MultiCoreWaveStep s₁ s₁') (w₁' : MultiCoreWaveStep s₁' s₁'')
    (w₂ : MultiCoreWaveStep s₂ s₂') (w₂' : MultiCoreWaveStep s₂' s₂'')
    (h1 : ∀ cid, corePcTrace cid s₁ w₁.evs = corePcTrace cid s₂ w₂.evs)
    (h2 : ∀ cid, corePcTrace cid s₁' w₁'.evs = corePcTrace cid s₂' w₂'.evs) :
    ∀ cid, corePcTrace cid s₁ (w₁.trans w₁').evs = corePcTrace cid s₂ (w₂.trans w₂').evs :=
  fun cid => corePcTrace_append_eq w₁.steps w₂.steps (h1 cid) (h2 cid)

/-! ## 2. N-Core Topologies (`1`, `3`, `4` Cores) & Inactive-Core Inertness -/

/-- Canonical active-core bitmasks for 1-core (`C0`), 3-core (`C0..C2`), and 4-core (`C0..C3`). -/
def bioMask1 : BitVec 4 := 1#4
def bioMask3 : BitVec 4 := 7#4
def bioMask4 : BitVec 4 := 15#4

/-- Any inactive core (`coreEnabled.get cid = false`) is permanently inert under arbitrary
`.coreStep cid clk` traces. -/
theorem inactiveCore_inert_trace (sys : BioSystem) (cid : CoreId) (clks : List (BitVec 30))
    (hdis : sys.coreEnabled.get cid = false) :
    BioSystemSteps (clks.map fun clk => .coreStep cid clk) sys sys := by
  induction clks with
  | nil => exact .nil sys
  | cons clk _ ih =>
    exact .cons (stepSystem_coreStep_disabled_eq sys cid clk hdis) ih

/-- Single-step zero-IO `CoreIoExec` steps on distinct cores commute to identical `BioSystem`s. -/
theorem kahn_local_coreIoExec_commute (sys : BioSystem) {c₁ c₂ : CoreId} (hne : c₁ ≠ c₂)
    {clk₁ clk₂ : BitVec 30} {cs₁ cs₂ : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {pcs₁ pcs₂ : List (BitVec 32)}
    (h₁ : CoreIoExec c₁ (sys.cores.get c₁) sys.shared [clk₁] cs₁ sh₁ [] pcs₁)
    (h₂ : CoreIoExec c₂ (sys.cores.get c₂) sys.shared [clk₂] cs₂ sh₂ [] pcs₂) :
    (stepSystem (stepSystem sys (.coreStep c₁ clk₁)).1 (.coreStep c₂ clk₂)).1 =
      (stepSystem (stepSystem sys (.coreStep c₂ clk₂)).1 (.coreStep c₁ clk₁)).1 := by
  have hstepEq : ∀ {cid : CoreId} {clk : BitVec 30} {cs : BioCoreState} {sh : BioSharedState}
      {pcs : List (BitVec 32)},
      CoreIoExec cid (sys.cores.get cid) sys.shared [clk] cs sh [] pcs →
      (stepCore cid (sys.cores.get cid) sys.shared { quantum := false, clkCount := clk }).2.1 =
        sh := fun h => by
    have hr := h.run_eq
    simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hr
    rcases hst : stepCore _ (sys.cores.get _) sys.shared { quantum := false, clkCount := _ } with
      ⟨_, sh', _⟩
    rw [hst] at hr
    exact (Prod.mk.inj hr).2
  exact kahn_local_steps_commute sys hne clk₁ clk₂
    (hstepEq h₁ ▸ h₁.localStepFrame) (hstepEq h₂ ▸ h₂.localStepFrame)

/-! ## 3. SPSC FIFO Channel Discipline (Depth `≤ 8`) & Permanent Unidirectional Ring -/

/-- A single-producer single-consumer (SPSC) hardware FIFO channel bounded by `bioFifoDepth = 8`. -/
structure SpscChannel where
  fid : FifoId
  producer : CoreId
  consumer : CoreId
  maxInFlight : Nat
  hbound : maxInFlight ≤ bioFifoDepth
  deriving DecidableEq

/-- A permanent unidirectional SPSC FIFO ring with startup-only `mv x28` broadcast and `0` `mv x29`
clears (models `p256_ecdh_3core`: `F0: C2→C0`, `F1: C0→C1`, `F2: C1→C2`, `F3: C1→C0`). -/
structure PermanentSpscRing where
  mask : BitVec 4
  channels : List SpscChannel
  startupSetter : CoreId
  startupBit : Fin 24
  zeroEventClears : Bool := true

/-- Static well-formedness check for a `PermanentSpscRing`: every channel's endpoints are active
under `mask`, `startupSetter` is active, and each `FifoId` has at most one channel. -/
def checkPermanentSpscRing (r : PermanentSpscRing) : Bool :=
  r.zeroEventClears &&
  r.mask.getLsbD r.startupSetter.val &&
  r.channels.all (fun ch =>
    r.mask.getLsbD ch.producer.val && r.mask.getLsbD ch.consumer.val &&
    ch.producer != ch.consumer && ch.maxInFlight ≤ bioFifoDepth) &&
  (r.channels.map SpscChannel.fid).Nodup

/-- Exact `p256_ecdh_3core` post-`ev0` permanent unidirectional SPSC FIFO ring (`F0..F3`,
1 startup `mv x28` from `C0` on `ev0`, 0 `mv x29`). -/
def p256Ecdh3CoreRing : PermanentSpscRing :=
  { mask := bioMask3
    channels :=
      [ ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, 8, by decide⟩
      , ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, 8, by decide⟩
      , ⟨⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, 8, by decide⟩
      , ⟨⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, 8, by decide⟩ ]
    startupSetter := ⟨0, by decide⟩
    startupBit := ⟨0, by decide⟩
    zeroEventClears := true }

theorem p256Ecdh3CoreRing_wf : checkPermanentSpscRing p256Ecdh3CoreRing = true := by decide

/-- Exact shared-state effect of a batch of `fifoPush` ops on FIFO `fid` within depth `≤ 8`. -/
theorem applyBioIoOps_fifoPush_batch (sh : BioSharedState) (fid : FifoId) (ws : List (BitVec 32))
    (hcap : (sh.fifos.get fid).entries.length + ws.length ≤ bioFifoDepth) :
    let sh' := applyBioIoOps sh (ws.map (.fifoPush fid))
    (sh'.fifos.get fid).entries = (sh.fifos.get fid).entries ++ ws ∧
    (∀ f' : FifoId, f' ≠ fid → sh'.fifos.get f' = sh.fifos.get f') ∧
    sh'.eventBits = sh.eventBits ∧ sh'.imems = sh.imems ∧ sh'.gpio = sh.gpio := by
  induction ws generalizing sh with
  | nil => exact ⟨by simp [applyBioIoOps], fun _ _ => rfl, rfl, rfl, rfl⟩
  | cons w rest ih =>
    have hwr : (sh.fifos.get fid).writable = true := by
      simp only [BioFifo.writable, decide_eq_true_eq]
      simp only [List.length_cons] at hcap
      omega
    let sh1 := applyBioIoOp sh (.fifoPush fid w)
    have hF1 : (sh1.fifos.get fid).entries = (sh.fifos.get fid).entries ++ [w] := by
      simp [sh1, applyBioIoOp, Vec4.get_set_same, BioFifo.push, hwr]
    have hO1 : ∀ f' : FifoId, f' ≠ fid → sh1.fifos.get f' = sh.fifos.get f' := fun f' hne => by
      simp [sh1, applyBioIoOp, Vec4.get_set_of_ne _ hne.symm]
    have hcap1 : (sh1.fifos.get fid).entries.length + rest.length ≤ bioFifoDepth := by
      rw [hF1, List.length_append]
      simp only [List.length_cons, List.length_nil] at hcap ⊢
      omega
    obtain ⟨hE, hO, hEv, hIm, hGp⟩ := ih sh1 hcap1
    refine ⟨?_, fun f' hf => (hO f' hf).trans (hO1 f' hf), hEv, hIm, hGp⟩
    simpa [applyBioIoOps, sh1, hF1, List.append_assoc] using hE

/-- Exact shared-state effect of a batch of `fifoPop` ops draining prefix `ws` from FIFO `fid`. -/
theorem applyBioIoOps_fifoPop_batch (sh : BioSharedState) (fid : FifoId)
    (ws rem : List (BitVec 32)) (hent : (sh.fifos.get fid).entries = ws ++ rem) :
    let sh' := applyBioIoOps sh (ws.map (.fifoPop fid))
    (sh'.fifos.get fid).entries = rem ∧
    (∀ f' : FifoId, f' ≠ fid → sh'.fifos.get f' = sh.fifos.get f') ∧
    sh'.eventBits = sh.eventBits ∧ sh'.imems = sh.imems ∧ sh'.gpio = sh.gpio := by
  induction ws generalizing sh with
  | nil => exact ⟨by simpa [applyBioIoOps] using hent, fun _ _ => rfl, rfl, rfl, rfl⟩
  | cons w rest ih =>
    let sh1 := applyBioIoOp sh (.fifoPop fid w)
    have hF1 : (sh1.fifos.get fid).entries = rest ++ rem := by
      simp only [sh1, applyBioIoOp, Vec4.get_set_same]
      cases hf : sh.fifos.get fid with
      | mk es lr =>
        simp only [hf] at hent
        simp [BioFifo.pop, hent]
    have hO1 : ∀ f' : FifoId, f' ≠ fid → sh1.fifos.get f' = sh.fifos.get f' := fun f' hne => by
      simp [sh1, applyBioIoOp, Vec4.get_set_of_ne _ hne.symm]
    obtain ⟨hE, hO, hEv, hIm, hGp⟩ := ih sh1 hF1
    exact ⟨hE, fun f' hf => (hO f' hf).trans (hO1 f' hf), hEv, hIm, hGp⟩

/-! ## 4. Totally-Ordered Daisy-Chain Events (`ev0..ev5`, `priority_demux`-Race-Free) -/

/-- 24-bit hardware event bitmask (`1 << bit`) for `mv x28` / `mv x29`. -/
def eventBitMask24 (bit : Fin 24) : BitVec 24 := 1#24 <<< bit.val

/-- 32-bit hardware event wait mask (`1 << bit`) for `mv x27` / `mv rd, x30`. -/
def eventBitMask32 (bit : Fin 24) : BitVec 32 := 1#32 <<< bit.val

/-- One causal edge in a totally-ordered BIO event daisy-chain (`ev0..ev5` or 3-bank ring):
`setter` sets bit `bit` (`mv x28`), `waiter` reloads `x27`, waits on `x30`, and optionally clears
`bit` (`mv x29`). -/
structure DaisyEventEdge where
  bit : Fin 24
  setter : CoreId
  waiter : CoreId
  clearAfterWait : Bool := true
  deriving DecidableEq

/-- `priority_demux` single-writer discipline (`bio_bdma.sv`): in any state satisfying `P`,
at most one core is enabled to issue `mv x28` (`canSet`) and at most one core is enabled to
issue `mv x29` (`canClr`), ruling out simultaneous `priority_demux` drops. -/
def PriorityDemuxRaceFree (P : BioSystem → Prop)
    (canSet canClr : CoreId → BioSystem → Prop) : Prop :=
  ∀ sys, P sys →
    (∀ c₁ c₂, canSet c₁ sys → canSet c₂ sys → c₁ = c₂) ∧
    (∀ c₁ c₂, canClr c₁ sys → canClr c₂ sys → c₁ = c₂)

theorem eventBitMask24_ne_zero (bit : Fin 24) : eventBitMask24 bit ≠ 0#24 := by
  intro h
  have hbit := congrArg (fun x => x.getLsbD bit.val) h
  have hlt : bit.val < 24 := bit.isLt
  simp [eventBitMask24, hlt, Nat.lt_irrefl] at hbit

theorem eventBitMask32_ne_zero (bit : Fin 24) : eventBitMask32 bit ≠ 0#32 := by
  intro h
  have hbit := congrArg (fun x => x.getLsbD bit.val) h
  have hlt : bit.val < 24 := bit.isLt
  simp [eventBitMask32, Nat.lt_irrefl] at hbit
  omega

theorem eventBitMask24_zeroExtend_eq (bit : Fin 24) :
    (eventBitMask24 bit).zeroExtend 32 = eventBitMask32 bit := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt : bit.val < 24 := bit.isLt
  simp only [eventBitMask24, eventBitMask32, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h24 : i < 24
  · simp [h24]
  · simp only [h24, decide_false, Bool.false_and]
    by_cases hlti : i < bit.val
    · simp [hlti]
    · have hne : i - bit.val ≠ 0 := by omega
      simp [hlti, BitVec.getLsbD_one, hne]

/-- Stutter safety of event wait blocking on `BioSystem` (zero Kraken types in signature). -/
theorem bioSystem_blocked_event_stutters {sys : BioSystem} {waiter : CoreId} (clk : BitVec 30)
    (hblk : (stepCore waiter (sys.cores.get waiter) sys.shared
      { quantum := false, clkCount := clk }).2.2 = .blocked .event) :
    (stepSystem sys (.coreStep waiter clk)).1 = sys :=
  stepSystem_coreStep_blocked_eq sys waiter clk hblk

/-- Before `setter` runs `mv x28`, a `waiter` core at `mv rd, x30` with `eventMask ≠ 0` and
`(eventMask &&& aggregatedEvents) = 0` deterministically blocks (`.blocked .event`) with zero
state change on `BioSystem`. -/
theorem bioSystem_evWait_blocked_before_set {sys : BioSystem} {waiter : CoreId}
    {d : DecodedBioInstr} {rd : Kraken.RISCV.Reg} (clk : BitVec 30)
    (hen : sys.coreEnabled.get waiter = true)
    (hnt : (sys.cores.get waiter).trapped = false)
    (hnp : (sys.cores.get waiter).pendingWb = none)
    (hdec : bioDecode
      (bioFetchHalf waiter sys.shared ((sys.cores.get waiter).pc &&& ~~~1#32))
      (bioFetchWord32 waiter sys.shared ((sys.cores.get waiter).pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI rd .x30 (.int64 0))
    (hm : (sys.cores.get waiter).eventMask ≠ 0#32)
    (he : ((sys.cores.get waiter).eventMask &&& sys.shared.aggregatedEvents) = 0#32) :
    stepSystem sys (.coreStep waiter clk) = (sys, some (.blocked .event)) := by
  have hblk := stepCore_evWait_blocked { quantum := false, clkCount := clk }
    hnt hnp hdec hwf hop hm he
  simp [stepSystem, hen, hblk, vec4_set_get_same]

/-- Setting event bit `bit` (`evSet (eventBitMask24 bit)`) guarantees that
`(eventBitMask32 bit &&& sh'.aggregatedEvents) ≠ 0#32`, unblocking any waiter on `bit`. -/
theorem evSet_enables_evWait (sh : BioSharedState) (bit : Fin 24) :
    (eventBitMask32 bit &&& (applyBioIoOp sh (.evSet (eventBitMask24 bit))).aggregatedEvents) ≠
      0#32 := by
  intro h
  have hget := congrArg (fun x => x.getLsbD bit.val) h
  have hlt : bit.val < 24 := bit.isLt
  have hlt32 : bit.val < 32 := by omega
  simp only [applyBioIoOp, BioSharedState.aggregatedEvents, eventBitMask32, eventBitMask24,
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_zero, hlt, hlt32, decide_true, Nat.lt_irrefl, decide_false, Bool.not_false,
    Nat.sub_self, BitVec.getLsbD_one, Bool.true_and, Bool.and_true, ↓reduceIte] at hget
  simp at hget

/-- Setting then clearing bit `bit` restores `eventBits` identically whenever `bit` was clear. -/
theorem evSet_then_evClr_restores (sh : BioSharedState) (bit : Fin 24)
    (hclear : (sh.eventBits &&& eventBitMask24 bit) = 0#24) :
    (applyBioIoOps sh [.evSet (eventBitMask24 bit), .evClr (eventBitMask24 bit)]).eventBits =
      sh.eventBits := by
  simp only [applyBioIoOps, List.foldl_cons, List.foldl_nil, applyBioIoOp]
  generalize sh.eventBits = e at hclear ⊢
  generalize eventBitMask24 bit = m at hclear ⊢
  wnf_bv

/-- **Composable Daisy-Chain Event Handshake Wave (`bioSystem_daisy_handshake_wave`):**
Composes a setter `CoreIoExec` (`evSet`) followed by a waiter `CoreIoExec` (`setEvMask` + `evWait`
+ optional `evClr`) into a single `.coreStep`-only `MultiCoreWaveStep` with exact `corePcTrace`. -/
noncomputable def bioSystem_daisy_handshake_wave {sys : BioSystem} {setter waiter : CoreId}
    {clksS clksW : List (BitVec 30)} {cS₁ cW₁ : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {opsS opsW : List BioIoOp} {pcsS pcsW : List (BitVec 32)}
    (hne : waiter ≠ setter)
    (henS : sys.coreEnabled.get setter = true)
    (henW : sys.coreEnabled.get waiter = true)
    (hS : CoreIoExec setter (sys.cores.get setter) sys.shared clksS cS₁ sh₁ opsS pcsS)
    (hW : CoreIoExec waiter (sys.cores.get waiter) sh₁ clksW cW₁ sh₂ opsW pcsW) :
    MultiCoreWaveStep sys
      { sys with cores := (sys.cores.set setter cS₁).set waiter cW₁, shared := sh₂ } :=
  let wS := coreIoExec_to_waveStep henS hS
  let sys1 : BioSystem := { sys with cores := sys.cores.set setter cS₁, shared := sh₁ }
  have hW' : CoreIoExec waiter (sys1.cores.get waiter) sys1.shared clksW cW₁ sh₂ opsW pcsW := by
    simpa [sys1, Vec4.get_set_of_ne _ hne.symm] using hW
  wS.trans (coreIoExec_to_waveStep (sys := sys1) henW hW')

/-! ## 5. Composable `KahnWavePlan` & `KahnMultiCoreSpec` → `mkMultiCoreBioContract` -/

/-- One scheduled segment of a multi-core Kahn wave plan: core `cid`, fixed clock samples `clks`,
and secret-independent pre-step PC list `pcs` + post-step PC `postPc`. -/
structure KahnSegDesc where
  cid : CoreId
  clks : List (BitVec 30)
  pcs : List (BitVec 32)
  postPc : BitVec 32

/-- Event list emitted by a `KahnSegDesc`. -/
noncomputable def KahnSegDesc.evs (seg : KahnSegDesc) : List BioEvent :=
  seg.clks.map fun clk => .coreStep seg.cid clk

/-- Event list emitted by a full multi-core wave schedule `segs`. -/
noncomputable def kahnPlanEvs (segs : List KahnSegDesc) : List BioEvent :=
  (segs.map KahnSegDesc.evs).flatten

theorem kahnPlanEvs_nil : kahnPlanEvs [] = [] := rfl

theorem kahnPlanEvs_cons (s : KahnSegDesc) (rest : List KahnSegDesc) :
    kahnPlanEvs (s :: rest) = s.evs ++ kahnPlanEvs rest := rfl

theorem kahnPlanEvs_only_coreStep (segs : List KahnSegDesc) :
    ∀ ev ∈ kahnPlanEvs segs, ∃ cid clk, ev = .coreStep cid clk := by
  induction segs with
  | nil =>
    intro _ h
    cases h
  | cons seg rest ih =>
    intro ev h
    rw [kahnPlanEvs_cons, List.mem_append] at h
    rcases h with h1 | h2
    · obtain ⟨clk, _, rfl⟩ := List.mem_map.mp h1
      exact ⟨seg.cid, clk, rfl⟩
    · exact ih ev h2

/-- Inductive execution witness that `sys` executes every segment in `segs` via `CoreIoExec`
on an enabled core, matching each segment's fixed `pcs` and `postPc`, ending at `sysFinal`. -/
inductive KahnPlanExec : List KahnSegDesc → BioSystem → BioSystem → Prop
  | nil (sys : BioSystem) : KahnPlanExec [] sys sys
  | cons {seg : KahnSegDesc} {rest : List KahnSegDesc} {sys sysFinal : BioSystem}
      {c₁ : BioCoreState} {sh₁ : BioSharedState} {ops : List BioIoOp}
      (hen : sys.coreEnabled.get seg.cid = true)
      (hExec : CoreIoExec seg.cid (sys.cores.get seg.cid) sys.shared seg.clks c₁ sh₁ ops seg.pcs)
      (hPostPc : c₁.pc = seg.postPc)
      (hRest : KahnPlanExec rest { sys with cores := sys.cores.set seg.cid c₁, shared := sh₁ }
        sysFinal) :
      KahnPlanExec (seg :: rest) sys sysFinal

/-- Lower any `KahnPlanExec` to `BioSystemSteps` along `kahnPlanEvs segs`. -/
theorem KahnPlanExec.toBioSystemSteps {segs : List KahnSegDesc} {s₀ s₁ : BioSystem}
    (h : KahnPlanExec segs s₀ s₁) :
    BioSystemSteps (kahnPlanEvs segs) s₀ s₁ := by
  induction h with
  | nil sys => exact .nil sys
  | cons hen hExec _ _ ih =>
    rw [kahnPlanEvs_cons]
    exact bioSystemSteps_append (coreIoExec_to_waveStep hen hExec).steps ih

theorem KahnPlanExec.runTrace_eq {segs : List KahnSegDesc} {s₀ s₁ : BioSystem}
    (h : KahnPlanExec segs s₀ s₁) :
    runTrace s₀ (kahnPlanEvs segs) = s₁ :=
  (bioSystemSteps_eq_runTrace h.toBioSystemSteps).symm

/-- **Automatic Multi-Core Uniform-PC CT Theorem (`KahnPlanExec.pcTrace_eq`):**
Whenever two systems `s₁, s₂` start with equal PCs on all 4 cores (`AllCorePcsEq s₁ s₂`) and both
satisfy `KahnPlanExec segs`, their `corePcTrace`s along `kahnPlanEvs segs` are **propositionally
identical on all 4 cores**! -/
theorem KahnPlanExec.pcTrace_eq {segs : List KahnSegDesc} {s₁ s₁' s₂ s₂' : BioSystem}
    (h1 : KahnPlanExec segs s₁ s₁') (h2 : KahnPlanExec segs s₂ s₂')
    (hpcs : AllCorePcsEq s₁ s₂) :
    ∀ cid : CoreId,
      corePcTrace cid s₁ (kahnPlanEvs segs) = corePcTrace cid s₂ (kahnPlanEvs segs) := by
  induction h1 generalizing s₂ s₂' with
  | nil sys =>
    cases h2
    intro cid
    simp [kahnPlanEvs_nil, corePcTrace, hpcs cid]
  | cons hen1 hExec1 hPost1 hRest1 ih =>
    cases h2 with
    | cons hen2 hExec2 hPost2 hRest2 =>
      have ⟨hSegCt, hpcsNext⟩ := coreIoExec_wave_pc_ct hpcs hen1 hen2 hExec1 hExec2
        (hPost1.trans hPost2.symm)
      have hRestCt := ih hRest2 hpcsNext
      intro cid
      rw [kahnPlanEvs_cons]
      exact corePcTrace_append_eq
        (coreIoExec_to_waveStep hen1 hExec1).steps
        (coreIoExec_to_waveStep hen2 hExec2).steps
        (hSegCt cid) (hRestCt cid)

/-- **Generic N-Core Kahn Composer Specification (`KahnMultiCoreSpec`):**
Bundles a fixed secret-independent `KahnSegDesc` wave schedule (erasing all per-core Kraken
`ByteSem`/`CTByteSem` proofs into `KahnPlanExec`) with view-invariant Kahn safety, lowering
directly into `MultiCoreKahn.mkMultiCoreBioContract`, `Safely`, `LiveRank`, and `qImemRam` CT. -/
structure KahnMultiCoreSpec (Inp : Type) (mask : BitVec 4) (imemPred : Vec4 Imem → Prop)
    (validInp : Inp → Prop) (feedInputs : Inp → BioSystem → BioSystem)
    (expectedOut : Inp → List (BitVec 32)) where
  KInv : Inp → BioSystem → Prop
  KDone : BioSystem → Prop
  inv_viewEq : ∀ inp s₁ s₂, BioCryptoViewEq s₁ s₂ → KInv inp s₁ → KInv inp s₂
  done_viewEq : ∀ s₁ s₂, BioCryptoViewEq s₁ s₂ → KDone s₁ → KDone s₂
  no_quantum : ∀ inp bio, KInv inp bio → ∀ cid : CoreId, bio.coreEnabled.get cid = true →
    NoQuantumAccess cid (bio.cores.get cid) bio.shared
  feed_pcs_eq : ∀ inp₁ inp₂ bio0, validInp inp₁ → validInp inp₂ →
    CryptoBioReadyState mask imemPred bio0 →
    AllCorePcsEq (feedInputs inp₁ bio0) (feedInputs inp₂ bio0)
  init_ok : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    KInv inp (feedInputs inp bio0)
  coreStep_preserves : ∀ inp bio cid clk, KInv inp bio → bio.coreEnabled.get cid = true →
    KInv inp (stepSystem bio (.coreStep cid clk)).1
  imem_preserved : ∀ inp bio, KInv inp bio → imemPred bio.shared.imems
  no_pre_done_traps : ∀ inp bio, KInv inp bio → ¬ KDone bio →
    ∀ cid : CoreId, (bio.cores.get cid).trapped = false
  done_coreStep_mono : ∀ inp bio cid clk, KInv inp bio → KDone bio →
    bio.coreEnabled.get cid = true → KDone (stepSystem bio (.coreStep cid clk)).1
  done_exact_output : ∀ inp bio, KInv inp bio → KDone bio →
    (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
    (expectedOut inp).length = 8 ∧ (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1
  plan : List KahnSegDesc
  plan_exec : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    ∃ bioDone, KahnPlanExec plan (feedInputs inp bio0) bioDone ∧ KDone bioDone

section KahnComposer

variable {Inp : Type} {mask : BitVec 4} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}

/-- Lower any `KahnMultiCoreSpec` directly to `MultiCoreKahn.MultiCoreExecSpec`. -/
noncomputable def KahnMultiCoreSpec.toMultiCoreExecSpec
    (spec : KahnMultiCoreSpec Inp mask imemPred validInp feedInputs expectedOut) :
    MultiCoreExecSpec Inp mask imemPred validInp feedInputs expectedOut :=
  { KInv := spec.KInv
    KDone := spec.KDone
    inv_viewEq := spec.inv_viewEq
    done_viewEq := spec.done_viewEq
    no_quantum := spec.no_quantum
    init_ok := spec.init_ok
    coreStep_preserves := spec.coreStep_preserves
    imem_preserved := spec.imem_preserved
    no_pre_done_traps := spec.no_pre_done_traps
    done_coreStep_mono := spec.done_coreStep_mono
    done_exact_output := spec.done_exact_output
    waveEvs := kahnPlanEvs spec.plan
    wave_only_coreStep := kahnPlanEvs_only_coreStep spec.plan
    wave_reaches_done := fun inp bio0 hI hR => by
      obtain ⟨bioDone, hExec, hDone⟩ := spec.plan_exec inp bio0 hI hR
      rwa [hExec.runTrace_eq]
    wave_pc_ct := fun inp₁ inp₂ bio0 hI1 hI2 hR => by
      obtain ⟨_, hExec1, _⟩ := spec.plan_exec inp₁ bio0 hI1 hR
      obtain ⟨_, hExec2, _⟩ := spec.plan_exec inp₂ bio0 hI2 hR
      exact hExec1.pcTrace_eq hExec2 (spec.feed_pcs_eq inp₁ inp₂ bio0 hI1 hI2 hR) }

/-- Construct a complete zero-Kraken-TCB `BioCryptoOpContract` via
`MultiCoreKahn.mkMultiCoreBioContract`. -/
noncomputable def KahnMultiCoreSpec.toBioContract
    (spec : KahnMultiCoreSpec Inp mask imemPred validInp feedInputs expectedOut) :
    BioCryptoOpContract Inp mask imemPred validInp feedInputs expectedOut :=
  mkMultiCoreBioContract spec.toMultiCoreExecSpec

/-- `Safely` theorem for any `KahnMultiCoreSpec`. -/
theorem KahnMultiCoreSpec.safely
    (spec : KahnMultiCoreSpec Inp mask imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState mask imemPred bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => spec.KDone bio ∧
        (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
      (feedInputs inp bio0) :=
  multiCore_safely spec.toMultiCoreExecSpec hI hR

/-- `LiveRank` fair termination theorem for any `KahnMultiCoreSpec`. -/
theorem KahnMultiCoreSpec.fair_terminates
    (spec : KahnMultiCoreSpec Inp mask imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState mask imemPred bio0) (rank : BioSystem → Nat)
    (hRankView : ∀ s₁ s₂, BioCryptoViewEq s₁ s₂ → rank s₁ = rank s₂)
    (hRankCore : ∀ bio cid clk, spec.KInv inp bio → bio.coreEnabled.get cid = true →
      rank (stepSystem bio (.coreStep cid clk)).1 ≤ rank bio)
    (hRankZero : ∀ bio, spec.KInv inp bio → rank bio = 0 → spec.KDone bio)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent) (h0 : tr 0 = feedInputs inp bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : WeakFairOn (fun i => 0 < rank (tr i))
      (fun i => rank (tr (i + 1)) < rank (tr i))) :
    LeadsTo (fun _ => True)
      (fun i => spec.KDone (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) :=
  multiCore_fair_terminates spec.toMultiCoreExecSpec hI hR rank hRankView hRankCore hRankZero
    tr evs h0 hEv hStep hFair

/-- **Timing-Only CT + Private-SRAM `O(1)` Lookup Timing Irrelevance:**
Combines `BioCryptoOpContract.timing_ct` (identical step counts and `corePcTrace`s on all 4 cores)
with `ImemRam.qImemRam_obs_irrelevant` (zero address-dependent timing on each core's single-cycle
`RAM_SP_1024_32`, supporting P-256 `O1_LUT8` private-SRAM comb indexing). -/
theorem KahnMultiCoreSpec.timing_ct_with_private_sram
    (spec : KahnMultiCoreSpec Inp mask imemPred validInp feedInputs expectedOut)
    {inp₁ inp₂ : Inp} {bio0 : BioSystem}
    (hI1 : validInp inp₁) (hI2 : validInp inp₂)
    (hR : CryptoBioReadyState mask imemPred bio0) :
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    ∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (feedInputs inp₁ bio0) bioDone₁ ∧
      BioSystemSteps evs (feedInputs inp₂ bio0) bioDone₂ ∧
      spec.KDone bioDone₁ ∧ spec.KDone bioDone₂ ∧
      (∀ cid : CoreId,
        corePcTrace cid (feedInputs inp₁ bio0) evs =
          corePcTrace cid (feedInputs inp₂ bio0) evs) := by
  obtain ⟨bioDone₁, hExec1, hDone1⟩ := spec.plan_exec inp₁ bio0 hI1 hR
  obtain ⟨bioDone₂, hExec2, hDone2⟩ := spec.plan_exec inp₂ bio0 hI2 hR
  refine ⟨qImemRam_obs_irrelevant, kahnPlanEvs spec.plan, bioDone₁, bioDone₂, ?_,
    hExec1.toBioSystemSteps, hExec2.toBioSystemSteps, hDone1, hDone2,
    hExec1.pcTrace_eq hExec2 (spec.feed_pcs_eq inp₁ inp₂ bio0 hI1 hI2 hR)⟩
  intro ev hm
  obtain ⟨_, _, rfl⟩ := kahnPlanEvs_only_coreStep spec.plan ev hm
  trivial

end KahnComposer

/-! ## 6. Generalized-Output Multi-Core Kahn Bundle (e.g. P-256 ECDSA `FLEVEL = [8, 0, 8, 5]`) -/

/-- **Generalized-Output Multi-Core Kahn Bundle (`KahnGeneralSpec`):**
Supports arbitrary output postconditions `Post : Inp → BioSystem → Prop` (such as P-256 ECDSA
`FLEVEL = [8, 0, 8, 5]` with `r` in `FIFO0`, `s` in `FIFO2`, and 5 timings in `FIFO3`) in
addition to the standard `FIFO2:8w + FIFO3:1w` contract of `MultiCoreKahn`. -/
structure KahnGeneralSpec (Inp : Type) (mask : BitVec 4) (imemPred : Vec4 Imem → Prop)
    (validInp : Inp → Prop) (feedInputs : Inp → BioSystem → BioSystem)
    (Post : Inp → BioSystem → Prop) where
  KInv : Inp → BioSystem → Prop
  KDone : BioSystem → Prop
  inv_viewEq : ∀ inp s₁ s₂, BioCryptoViewEq s₁ s₂ → KInv inp s₁ → KInv inp s₂
  done_viewEq : ∀ s₁ s₂, BioCryptoViewEq s₁ s₂ → KDone s₁ → KDone s₂
  no_quantum : ∀ inp bio, KInv inp bio → ∀ cid : CoreId, bio.coreEnabled.get cid = true →
    NoQuantumAccess cid (bio.cores.get cid) bio.shared
  feed_pcs_eq : ∀ inp₁ inp₂ bio0, validInp inp₁ → validInp inp₂ →
    CryptoBioReadyState mask imemPred bio0 →
    AllCorePcsEq (feedInputs inp₁ bio0) (feedInputs inp₂ bio0)
  init_ok : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    KInv inp (feedInputs inp bio0)
  coreStep_preserves : ∀ inp bio cid clk, KInv inp bio → bio.coreEnabled.get cid = true →
    KInv inp (stepSystem bio (.coreStep cid clk)).1
  done_post : ∀ inp bio, KInv inp bio → KDone bio → Post inp bio
  plan : List KahnSegDesc
  plan_exec : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    ∃ bioDone, KahnPlanExec plan (feedInputs inp bio0) bioDone ∧ KDone bioDone

theorem KahnGeneralSpec.safely_and_ct {Inp mask imemPred validInp feedInputs Post}
    (spec : KahnGeneralSpec Inp mask imemPred validInp feedInputs Post)
    {inp₁ inp₂ : Inp} {bio0 : BioSystem}
    (hI1 : validInp inp₁) (hI2 : validInp inp₂)
    (hR : CryptoBioReadyState mask imemPred bio0) :
    Safely cryptoEnvStepTrans (fun bio => spec.KDone bio ∧ Post inp₁ bio)
      (feedInputs inp₁ bio0) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    ∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (feedInputs inp₁ bio0) bioDone₁ ∧
      BioSystemSteps evs (feedInputs inp₂ bio0) bioDone₂ ∧
      spec.KDone bioDone₁ ∧ Post inp₁ bioDone₁ ∧
      spec.KDone bioDone₂ ∧ Post inp₂ bioDone₂ ∧
      (∀ cid : CoreId,
        corePcTrace cid (feedInputs inp₁ bio0) evs =
          corePcTrace cid (feedInputs inp₂ bio0) evs) := by
  have hStepPres : ∀ inp bio ev, spec.KInv inp bio → IsCryptoEnvBioEvent ev →
      spec.KInv inp (stepSystem bio ev).1 := fun inp bio ev hInv hEv =>
    cryptoEnv_step_dispatch hEv (spec.no_quantum inp bio hInv)
      (fun _ hv => spec.inv_viewEq inp bio _ hv hInv)
      (fun cid clk hen => spec.coreStep_preserves inp bio cid clk hInv hen)
  have hSafely : Safely cryptoEnvStepTrans (fun bio => spec.KDone bio ∧ Post inp₁ bio)
      (feedInputs inp₁ bio0) :=
    ⟨spec.KInv inp₁, spec.init_ok inp₁ bio0 hI1 hR, fun y hy =>
      (Classical.em (spec.KDone y)).elim
        (fun hd => .inl ⟨hd, spec.done_post inp₁ y hy hd⟩)
        (fun _ => .inr ⟨spec.KInv inp₁, fun _ => hStepPres inp₁ y _ hy, fun _ => id⟩)⟩
  obtain ⟨bioDone₁, hExec1, hDone1⟩ := spec.plan_exec inp₁ bio0 hI1 hR
  obtain ⟨bioDone₂, hExec2, hDone2⟩ := spec.plan_exec inp₂ bio0 hI2 hR
  have hEvsOk : ∀ ev ∈ kahnPlanEvs spec.plan, IsCryptoEnvBioEvent ev := fun ev hm => by
    obtain ⟨_, _, rfl⟩ := kahnPlanEvs_only_coreStep spec.plan ev hm
    trivial
  have hReachInv : ∀ {inp} {s0 s1} {es}, BioSystemSteps es s0 s1 →
      (∀ ev ∈ es, IsCryptoEnvBioEvent ev) → spec.KInv inp s0 → spec.KInv inp s1 := by
    intro inp s0 s1 es hs
    induction hs with
    | nil _ => exact fun _ h0 => h0
    | cons hst _ ih =>
      intro hes h0
      exact ih (fun e he => hes e (List.mem_cons_of_mem _ he))
        (hst ▸ hStepPres inp _ _ h0 (hes _ (List.mem_cons_self ..)))
  have hInv1 := hReachInv hExec1.toBioSystemSteps hEvsOk (spec.init_ok inp₁ bio0 hI1 hR)
  have hInv2 := hReachInv hExec2.toBioSystemSteps hEvsOk (spec.init_ok inp₂ bio0 hI2 hR)
  exact ⟨hSafely, qImemRam_obs_irrelevant, kahnPlanEvs spec.plan, bioDone₁, bioDone₂, hEvsOk,
    hExec1.toBioSystemSteps, hExec2.toBioSystemSteps, hDone1, spec.done_post inp₁ _ hInv1 hDone1,
    hDone2, spec.done_post inp₂ _ hInv2 hDone2,
    hExec1.pcTrace_eq hExec2 (spec.feed_pcs_eq inp₁ inp₂ bio0 hI1 hI2 hR)⟩

/-! ## 7. Per-Core Fabricated `1,202`-FF `qPicoRv32` Lift (Zero Kraken in Statement) -/

/-- **Per-Core `CoreIoExec` → Fabricated `1,202`-FF `qPicoRv32` Lift (`coreIoExec_to_qPicoRv32`):**
Lifts any clock-polymorphic `n`-step `CoreIoExec` proof on BIO core `cid` directly onto the
fabricated `1,202`-FF Quartz `qPicoRv32` model under arbitrary `BusLive readys` wait states and
arbitrary non-quantum per-cycle `envs : Nat → BioCoreEnv` — with **ZERO Kraken types** in the
theorem statement. -/
theorem coreIoExec_to_qPicoRv32 (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys)
    (hrel : CoreBoundaryRel cid q core shared)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (Inv : BioCoreState → BioSharedState → Prop)
    (Post : BioCoreState → BioSharedState → Prop)
    (hInv0 : Inv core shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh e
      Inv c' sh')
    (hExec : ∀ clks : List (BitVec 30), clks.length = n →
      ∃ c' sh' ops pcs, CoreIoExec cid core shared clks c' sh' ops pcs ∧ Post c' sh') :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧
      stepEnvs.length = n ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid core shared stepEnvs
      runPicoCoreStream cid q shared envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      Post core' shared' := by
  have hSpec : ∀ stepEnvs : List BioCoreEnv, stepEnvs.length = n →
      (∀ e ∈ stepEnvs, e.quantum = false) →
      let (core', shared') := bioCoreSteps cid core shared stepEnvs
      Post core' shared' := by
    intro stepEnvs hLen hQ
    let clks := stepEnvs.map BioCoreEnv.clkCount
    have hEq : nonQuantumEnvs clks = stepEnvs := by
      clear hLen
      induction stepEnvs with
      | nil => rfl
      | cons e rest ih =>
        have heq0 : e.quantum = false := hQ e (List.mem_cons_self ..)
        have hrest := ih (fun x hx => hQ x (List.mem_cons_of_mem _ hx))
        cases e
        simp_all [clks, nonQuantumEnvs]
    obtain ⟨c', sh', _, _, hIo, hPost⟩ := hExec clks (by simp [clks, hLen])
    have hr := hIo.run_eq
    rw [hEq] at hr
    rw [hr]
    exact hPost
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel'⟩ :=
    qPicoRv32_refines_bioCoreSteps_stream cid q core shared envs readys t0 n
      hlive hrel Inv hInv0 hInvPre hInvNext
  have hAllNoQ : ∀ e ∈ stepEnvs, e.quantum = false := by
    have hWalk : ∀ (es : List BioCoreEnv) (t k : Nat),
        StreamSampleAligned envs t k es → ∀ e ∈ es, e.quantum = false := by
      intro es
      induction es with
      | nil =>
        intro _ _ _ _ hm
        cases hm
      | cons e0 rest ih =>
        intro t k ha e hm
        rcases ha with ⟨k1, tRd, tWb, _, _, _, _, _, rfl, hrest⟩
        rcases List.mem_cons.mp hm with rfl | hmem
        · exact hNoQEnv tWb
        · exact ih (t + k1) (k - k1) hrest e hmem
    exact hWalk stepEnvs t0 K hAlign
  exact ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hSpec stepEnvs hLen hAllNoQ⟩

/-- **From-Reset Per-Core `CoreIoExec` → Fabricated `1,202`-FF `qPicoRv32` Lift:**
Starts directly from active-low reset (`rstInp.resetn = 0#1`) on fabricated `qPicoRv32.stepFn`,
establishes `CoreBoundaryRel` on `BioCoreState.reset core0`, and lifts any clock-polymorphic
`CoreIoExec` postcondition onto `runPicoCoreStream` (`1 + K` cycles). -/
theorem coreIoExec_from_reset_to_qPicoRv32 (cid : CoreId) (q0 : PicoRv32State)
    (core0 : BioCoreState) (shared : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt cid shared 0#32)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (Inv : BioCoreState → BioSharedState → Prop)
    (Post : BioCoreState → BioSharedState → Prop)
    (hInv0 : Inv (BioCoreState.reset core0) shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh e
      Inv c' sh')
    (hExec : ∀ clks : List (BitVec 30), clks.length = n →
      ∃ c' sh' ops pcs,
        CoreIoExec cid (BioCoreState.reset core0) shared clks c' sh' ops pcs ∧ Post c' sh') :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧
      stepEnvs.length = n ∧
      StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      Post core' shared' := by
  intro qRst
  obtain ⟨qPost, hStep1, hRel1⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr cid q0 core0 shared (envs t0) (readys t0) rstInp
      hregs0 hnqr0 hrst hnqrPc0
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost⟩ :=
    coreIoExec_to_qPicoRv32 cid qPost (BioCoreState.reset core0) shared envs readys
      (t0 + 1) n hlive hRel1 hNoQEnv Inv Post hInv0 hInvPre hInvNext hExec
  have hRunAll : runPicoCoreStream cid qRst shared envs readys t0 (1 + K) =
      runPicoCoreStream cid qPost shared envs readys (t0 + 1) K := by
    rw [runPicoCoreStream_add]
    change runPicoCoreStream cid (stepPicoCore cid qRst shared (envs t0) (readys t0)).1
      (stepPicoCore cid qRst shared (envs t0) (readys t0)).2 envs readys (t0 + 1) K = _
    rw [hStep1]
  exact ⟨K, stepEnvs, q', hK, hLen, hAlign, hRunAll.trans hRun, hRel', hPost⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
